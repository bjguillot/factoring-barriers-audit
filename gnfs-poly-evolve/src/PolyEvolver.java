import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.List;
import java.util.Random;

/**
 * PolyEvolver (JDK 21+, tested on JDK 27)
 *
 * True Prest-Zimmermann (2012) non-linear degree-(3,3) GNFS polynomial
 * selection engine with exact 3D skewed LLL, two-stage norm->alpha screening,
 * multi-core parallelization, and a 2D MAP-Elites discovery loop.
 *
 * Algebraic invariant:
 *   c = (p^2, p*m, m^2, (m^3 - k*N)/p) with m^3 == k*N (mod p), gcd(p, m) = 1.
 *   Primitive Z-basis of Lambda_perp = {v in Z^4 : v . c = 0}:
 *     b1 = (m, -p, 0, 0),  b2 = (0, m, -p, 0),  b3 = (x0, x1, t, 1).
 *   Theoretical optimum: p ~ N^(1/4), S ~ N^(1/12) -> balanced 3D skewed norms
 *   ~ N^(5/24) and resultant O(N^(5/4)).
 */
public final class PolyEvolver {

    private static final BigInteger ZERO  = BigInteger.ZERO;
    private static final BigInteger ONE   = BigInteger.ONE;
    private static final BigInteger THREE = BigInteger.valueOf(3);

    // -------------------------------------------------------------------------
    // Exact Rationals for Drift-Free 3D Gram-Schmidt inside LLL
    // -------------------------------------------------------------------------
    private record Rat(BigInteger num, BigInteger den) {
        static final Rat ZERO_R = new Rat(ZERO, ONE);

        Rat {
            if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
            if (num.signum() == 0) {
                den = ONE;
            } else {
                BigInteger g = num.gcd(den);
                if (!g.equals(ONE)) { num = num.divide(g); den = den.divide(g); }
            }
        }

        Rat add(Rat o) { return new Rat(num.multiply(o.den).add(o.num.multiply(den)), den.multiply(o.den)); }
        Rat sub(Rat o) { return new Rat(num.multiply(o.den).subtract(o.num.multiply(den)), den.multiply(o.den)); }
        Rat mul(Rat o) { return new Rat(num.multiply(o.num), den.multiply(o.den)); }
        Rat div(Rat o) { return new Rat(num.multiply(o.den), den.multiply(o.num)); }
        BigInteger roundNearest() { return roundedDiv(num, den); }
        int compareTo(Rat o) { return num.multiply(o.den).compareTo(o.num.multiply(den)); }
    }

    // -------------------------------------------------------------------------
    // EVOLVE-BLOCK START: Parametric Genome & Prest-Zimmermann (3,3) Engine
    // -------------------------------------------------------------------------
    public record SearchGenome(
            double pExpMin,        // prime p ~ N^alpha, optimal alpha ~ 0.25
            double pExpMax,
            double skewScaleMin,   // skewness S ~ skewScale * N^(1/12)
            double skewScaleMax,
            int maxMultiplierK,    // k in {1, ..., maxMultiplierK} for k*N
            int mShiftRadius,      // test m = m0 + dm*p around (kN)^(1/3)
            int numTrials,         // total (p, k, S) trials per modulus
            int topKForAlpha,      // Stage-2 survivors promoted to Hensel alpha
            int rotRadius,         // rotation f + r1*v3, g + r2*v3
            int shiftRadius        // translation x -> x + t
    ) {
        public static SearchGenome defaultSeed() {
            return new SearchGenome(0.16, 0.27, 0.55, 1.85, 3, 1, 36, 8, 2, 1);
        }

        public SearchGenome mutate(Random rng) {
            double pMin = clamp(pExpMin + rng.nextGaussian() * 0.02, 0.08, 0.24);
            double pMax = clamp(Math.max(pMin + 0.025, pExpMax + rng.nextGaussian() * 0.02), 0.14, 0.30);
            double sMin = clamp(skewScaleMin * Math.exp(rng.nextGaussian() * 0.15), 0.20, 2.0);
            double sMax = clamp(Math.max(sMin * 1.15, skewScaleMax * Math.exp(rng.nextGaussian() * 0.15)), 0.5, 5.0);
            int maxK = clampInt(maxMultiplierK + (rng.nextInt(3) - 1), 1, 6);
            int mR = clampInt(mShiftRadius + (rng.nextInt(3) - 1), 0, 2);
            int rR = clampInt(rotRadius + (rng.nextInt(3) - 1), 0, 3);
            int tR = clampInt(shiftRadius + (rng.nextInt(3) - 1), 0, 2);
            return new SearchGenome(pMin, pMax, sMin, sMax, maxK, mR, numTrials, topKForAlpha, rR, tR);
        }
    }

    private record Stage1Candidate(
            BigInteger[] u,       // cubic 1
            BigInteger[] w,       // cubic 2
            BigInteger[] rotVec,  // unused 3rd LLL basis vector for rotation
            double normSum,
            double optSkew
    ) {}

    public static Baselines.BaselineResult generatePrestZimmermannDeg33(
            BigInteger N, SearchGenome genome, GnfsPolyScorer.MurphyParams mp) {
        int bits = N.bitLength();
        double baseSkew = Math.pow(2.0, bits / 12.0);
        BigInteger maxResQuot = ONE.shiftLeft(bits / 4 + 32);

        List<Stage1Candidate> stage1 = new ArrayList<>();
        int trials = genome.numTrials();

        for (int tr = 0; tr < trials; tr++) {
            double frac = (trials <= 1) ? 0.5 : (double) tr / (trials - 1);
            double alpha = genome.pExpMin() + frac * (genome.pExpMax() - genome.pExpMin());
            double sFrac = ((tr * 7) % Math.max(1, trials)) / (double) Math.max(1, trials);
            double skewMult = genome.skewScaleMin() + sFrac * (genome.skewScaleMax() - genome.skewScaleMin());
            int multK = 1 + (tr % genome.maxMultiplierK());

            // Target prime p == 2 (mod 3) of bit-length ~ alpha * bits
            int pBits = Math.max(5, Math.min(bits / 3 - 2, (int) Math.round(alpha * bits)));
            BigInteger pStart = ONE.shiftLeft(pBits - 1)
                    .add(BigInteger.valueOf((tr + 1L) * 1009L).mod(ONE.shiftLeft(Math.max(1, pBits - 2))));
            BigInteger p = nextPrimeMod3Eq2(pStart, N);

            BigInteger kN = N.multiply(BigInteger.valueOf(multK));
            BigInteger kNModP = kN.mod(p);
            if (kNModP.signum() == 0) continue;

            // Unique cube root mod p (since p == 2 mod 3): exp = (2p - 1) / 3
            BigInteger exp = p.shiftLeft(1).subtract(ONE).divide(THREE);
            BigInteger m0 = kNModP.modPow(exp, p);
            if (!m0.modPow(THREE, p).equals(kNModP)) {
                throw new AssertionError("Cube root mod p failed");
            }

            BigInteger mTarget = nthRootFloor(kN, 3);
            BigInteger baseStep = roundedDiv(mTarget.subtract(m0), p);
            BigInteger skewInt = BigInteger.valueOf(Math.max(1L, Math.round(baseSkew * skewMult)));

            for (int dm = -genome.mShiftRadius(); dm <= genome.mShiftRadius(); dm++) {
                BigInteger m = m0.add(baseStep.add(BigInteger.valueOf(dm)).multiply(p));
                if (m.signum() <= 0 || !p.gcd(m).equals(ONE)) continue;

                BigInteger c3 = divideExact(m.pow(3).subtract(kN), p);
                BigInteger[][] basis = buildPrimitiveOrthogonalBasis(p, m, c3);
                skewedLLL3D(basis, skewInt);

                // Test every cubic pair (i, j) and pair it with the unused 3rd basis vector k
                for (int i = 0; i < 3; i++) {
                    if (basis[i][3].signum() == 0) continue;
                    for (int j = i + 1; j < 3; j++) {
                        if (basis[j][3].signum() == 0) continue;
                        int unused = 3 - i - j;

                        BigInteger[] u = GnfsPolyScorer.makePrimitive(basis[i]);
                        BigInteger[] w = GnfsPolyScorer.makePrimitive(basis[j]);
                        // Reject pairs whose cubic-eliminated combination drops below degree 2
                        BigInteger diffDeg2 = w[3].multiply(u[2]).subtract(u[3].multiply(w[2]));
                        if (diffDeg2.signum() == 0) continue;

                        double optS = GnfsPolyScorer.optimizeSkewness(u, w);
                        double normSum = GnfsPolyScorer.logSkewedL2Norm(u, optS)
                                + GnfsPolyScorer.logSkewedL2Norm(w, optS);
                        stage1.add(new Stage1Candidate(u, w, basis[unused], normSum, optS));
                    }
                }
            }
        }

        if (stage1.isEmpty()) return null;
        stage1.sort(Comparator.comparingDouble(Stage1Candidate::normSum));

        // Stage 2: Fast root-property rotation (p <= 250) on topK norm survivors,
        // then full exact GnfsPolyScorer certification (p <= 2000, Murphy E).
        int limit = Math.min(genome.topKForAlpha(), stage1.size());
        Baselines.BaselineResult best = null;

        for (int idx = 0; idx < limit; idx++) {
            Stage1Candidate cand = stage1.get(idx);
            BigInteger[] bestU = cand.u();
            BigInteger[] bestW = cand.w();

            if (genome.rotRadius() > 0 && cand.rotVec() != null) {
                bestU = optimizeRotationSingle(cand.u(), cand.rotVec(), cand.optSkew(), genome.rotRadius());
                bestW = optimizeRotationSingle(cand.w(), cand.rotVec(), cand.optSkew(), genome.rotRadius());
            }

            double bestFastProxy = Double.POSITIVE_INFINITY;
            BigInteger[] finalU = bestU;
            BigInteger[] finalW = bestW;
            for (int dt = -genome.shiftRadius(); dt <= genome.shiftRadius(); dt++) {
                BigInteger[] su = (dt == 0) ? bestU : GnfsPolyScorer.makePrimitive(
                        Baselines.translatePoly(bestU, BigInteger.valueOf(dt)));
                BigInteger[] sw = (dt == 0) ? bestW : GnfsPolyScorer.makePrimitive(
                        Baselines.translatePoly(bestW, BigInteger.valueOf(dt)));
                double optS = GnfsPolyScorer.optimizeSkewness(su, sw);
                double fp = GnfsPolyScorer.logSkewedL2Norm(su, optS)
                        + GnfsPolyScorer.logSkewedL2Norm(sw, optS)
                        + GnfsPolyScorer.murphyAlpha(su, 250)
                        + GnfsPolyScorer.murphyAlpha(sw, 250);
                if (fp < bestFastProxy) {
                    bestFastProxy = fp;
                    finalU = su;
                    finalW = sw;
                }
            }

            GnfsPolyScorer.PolyPair pair = new GnfsPolyScorer.PolyPair(finalU, finalW);
            GnfsPolyScorer.ScoreReport rep = GnfsPolyScorer.score(pair, N, 3, 3, maxResQuot, mp);
            if (rep.valid() && (best == null || rep.murphyE() > best.score().murphyE())) {
                best = new Baselines.BaselineResult(pair, rep);
            }
        }
        return best;
    }

    private static BigInteger[] optimizeRotationSingle(
            BigInteger[] poly, BigInteger[] rotVec, double skew, int radius) {
        double bestScore = GnfsPolyScorer.logSkewedL2Norm(poly, skew)
                + GnfsPolyScorer.murphyAlpha(poly, 250);
        BigInteger[] best = poly;
        for (int r = -radius; r <= radius; r++) {
            if (r == 0) continue;
            BigInteger br = BigInteger.valueOf(r);
            BigInteger[] cand = new BigInteger[4];
            for (int i = 0; i < 4; i++) cand[i] = poly[i].add(br.multiply(rotVec[i]));
            if (cand[3].signum() == 0) continue;
            cand = GnfsPolyScorer.makePrimitive(cand);
            double sc = GnfsPolyScorer.logSkewedL2Norm(cand, skew)
                    + GnfsPolyScorer.murphyAlpha(cand, 250);
            if (sc < bestScore) {
                bestScore = sc;
                best = cand;
            }
        }
        return best;
    }
    // -------------------------------------------------------------------------
    // EVOLVE-BLOCK END
    // -------------------------------------------------------------------------

    private static BigInteger[][] buildPrimitiveOrthogonalBasis(
            BigInteger p, BigInteger m, BigInteger c3) {
        BigInteger mInv = m.mod(p).modInverse(p);
        BigInteger t = c3.negate().multiply(mInv).multiply(mInv).mod(p);
        if (t.shiftLeft(1).compareTo(p) > 0) t = t.subtract(p);

        BigInteger w = divideExact(t.multiply(m).multiply(m).add(c3), p);
        BigInteger[] eg = extGcd(p, m); // eg[1]*p + eg[2]*m == 1
        BigInteger x0 = w.negate().multiply(eg[1]);
        BigInteger x1 = w.negate().multiply(eg[2]);

        BigInteger qRed = roundedDiv(x0, m);
        x0 = x0.subtract(qRed.multiply(m));
        x1 = x1.add(qRed.multiply(p));

        BigInteger[] b1 = {m, p.negate(), ZERO, ZERO};
        BigInteger[] b2 = {ZERO, m, p.negate(), ZERO};
        BigInteger[] b3 = {x0, x1, t, ONE};

        BigInteger check = x0.multiply(p).multiply(p)
                .add(x1.multiply(p).multiply(m))
                .add(t.multiply(m).multiply(m))
                .add(c3);
        if (check.signum() != 0) {
            throw new AssertionError("Orthogonal basis invariant failed");
        }
        return new BigInteger[][]{b1, b2, b3};
    }

    private static void skewedLLL3D(BigInteger[][] B, BigInteger S) {
        BigInteger s2 = S.multiply(S);
        BigInteger s4 = s2.multiply(s2);
        BigInteger s6 = s4.multiply(s2);
        BigInteger[] W = {ONE, s2, s4, s6};
        Rat delta = new Rat(BigInteger.valueOf(99), BigInteger.valueOf(100));

        Rat[][] mu = new Rat[3][3];
        Rat[] bNorm = new Rat[3];
        computeGramSchmidt3D(B, W, mu, bNorm);

        BigInteger initGramDet = weightedGramDet3D(B, W);

        int k = 1;
        int iters = 0;
        while (k < 3 && iters++ < 2000) {
            for (int j = k - 1; j >= 0; j--) {
                BigInteger q = mu[k][j].roundNearest();
                if (q.signum() != 0) {
                    for (int c = 0; c < 4; c++) {
                        B[k][c] = B[k][c].subtract(q.multiply(B[j][c]));
                    }
                    computeGramSchmidt3D(B, W, mu, bNorm);
                }
            }
            Rat muSq = mu[k][k - 1].mul(mu[k][k - 1]);
            Rat rhs = delta.sub(muSq).mul(bNorm[k - 1]);
            if (bNorm[k].compareTo(rhs) >= 0) {
                k++;
            } else {
                BigInteger[] tmp = B[k];
                B[k] = B[k - 1];
                B[k - 1] = tmp;
                computeGramSchmidt3D(B, W, mu, bNorm);
                k = Math.max(k - 1, 1);
            }
        }

        // Certify exact 3D LLL convergence, Gram determinant, size-reduction, and Lovasz conditions
        if (k != 3) {
            throw new AssertionError("skewedLLL3D hit iteration cap without converging");
        }
        if (!weightedGramDet3D(B, W).equals(initGramDet)) {
            throw new AssertionError("skewedLLL3D weighted Gram determinant changed");
        }
        for (int i = 1; i < 3; i++) {
            for (int j = 0; j < i; j++) {
                if (mu[i][j].num().abs().shiftLeft(1).compareTo(mu[i][j].den()) > 0) {
                    throw new AssertionError("skewedLLL3D size-reduction violated at (" + i + "," + j + ")");
                }
            }
            Rat muSq = mu[i][i - 1].mul(mu[i][i - 1]);
            Rat rhs = delta.sub(muSq).mul(bNorm[i - 1]);
            if (bNorm[i].compareTo(rhs) < 0) {
                throw new AssertionError("skewedLLL3D Lovasz condition violated at i=" + i);
            }
        }
    }

    private static BigInteger weightedDotBig(BigInteger[] a, BigInteger[] b, BigInteger[] W) {
        BigInteger acc = ZERO;
        for (int c = 0; c < 4; c++) {
            if (a[c].signum() == 0 || b[c].signum() == 0) continue;
            acc = acc.add(a[c].multiply(b[c]).multiply(W[c]));
        }
        return acc;
    }

    private static BigInteger weightedGramDet3D(BigInteger[][] B, BigInteger[] W) {
        BigInteger g00 = weightedDotBig(B[0], B[0], W);
        BigInteger g01 = weightedDotBig(B[0], B[1], W);
        BigInteger g02 = weightedDotBig(B[0], B[2], W);
        BigInteger g11 = weightedDotBig(B[1], B[1], W);
        BigInteger g12 = weightedDotBig(B[1], B[2], W);
        BigInteger g22 = weightedDotBig(B[2], B[2], W);
        return g00.multiply(g11.multiply(g22).subtract(g12.multiply(g12)))
                .subtract(g01.multiply(g01.multiply(g22).subtract(g12.multiply(g02))))
                .add(g02.multiply(g01.multiply(g12).subtract(g11.multiply(g02))));
    }

    private static void computeGramSchmidt3D(
            BigInteger[][] B, BigInteger[] W, Rat[][] mu, Rat[] bNorm) {
        Rat[][] bStar = new Rat[3][4];
        for (int i = 0; i < 3; i++) {
            for (int c = 0; c < 4; c++) bStar[i][c] = new Rat(B[i][c], ONE);
            for (int j = 0; j < i; j++) {
                Rat dot = weightedDotRat(B[i], bStar[j], W);
                mu[i][j] = dot.div(bNorm[j]);
                for (int c = 0; c < 4; c++) {
                    bStar[i][c] = bStar[i][c].sub(mu[i][j].mul(bStar[j][c]));
                }
            }
            Rat norm = Rat.ZERO_R;
            for (int c = 0; c < 4; c++) {
                if (bStar[i][c].num().signum() != 0) {
                    norm = norm.add(bStar[i][c].mul(bStar[i][c]).mul(new Rat(W[c], ONE)));
                }
            }
            bNorm[i] = norm;
        }
    }

    private static Rat weightedDotRat(BigInteger[] a, Rat[] b, BigInteger[] W) {
        Rat acc = Rat.ZERO_R;
        for (int c = 0; c < 4; c++) {
            if (a[c].signum() == 0 || b[c].num().signum() == 0) continue;
            acc = acc.add(new Rat(a[c].multiply(W[c]), ONE).mul(b[c]));
        }
        return acc;
    }

    private static BigInteger nextPrimeMod3Eq2(BigInteger start, BigInteger N) {
        BigInteger p = start.max(BigInteger.valueOf(5)).nextProbablePrime();
        while (p.mod(THREE).intValue() != 2 || N.mod(p).signum() == 0) {
            p = p.nextProbablePrime();
        }
        return p;
    }

    private static BigInteger[] extGcd(BigInteger a, BigInteger b) {
        BigInteger oldR = a, r = b, oldS = ONE, s = ZERO, oldT = ZERO, t = ONE;
        while (r.signum() != 0) {
            BigInteger[] qr = oldR.divideAndRemainder(r);
            oldR = r; r = qr[1];
            BigInteger ns = oldS.subtract(qr[0].multiply(s)); oldS = s; s = ns;
            BigInteger nt = oldT.subtract(qr[0].multiply(t)); oldT = t; t = nt;
        }
        if (oldR.signum() < 0) { oldR = oldR.negate(); oldS = oldS.negate(); oldT = oldT.negate(); }
        return new BigInteger[]{oldR, oldS, oldT};
    }

    private static BigInteger roundedDiv(BigInteger num, BigInteger den) {
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        BigInteger half = den.shiftRight(1);
        return (num.signum() >= 0) ? num.add(half).divide(den) : num.subtract(half).divide(den);
    }

    private static BigInteger divideExact(BigInteger num, BigInteger den) {
        BigInteger[] qr = num.divideAndRemainder(den);
        if (qr[1].signum() != 0) throw new AssertionError("Exact division failed: rem=" + qr[1]);
        return qr[0];
    }

    private static BigInteger nthRootFloor(BigInteger n, int k) {
        int bits = (n.bitLength() + k - 1) / k;
        BigInteger x = ONE.shiftLeft(bits);
        BigInteger kBig = BigInteger.valueOf(k);
        BigInteger km1 = BigInteger.valueOf(k - 1);
        while (true) {
            BigInteger next = km1.multiply(x).add(n.divide(x.pow(k - 1))).divide(kBig);
            if (next.compareTo(x) >= 0) return x;
            x = next;
        }
    }

    private static double clamp(double v, double lo, double hi) { return Math.max(lo, Math.min(hi, v)); }
    private static int clampInt(int v, int lo, int hi) { return Math.max(lo, Math.min(hi, v)); }

    // -------------------------------------------------------------------------
    // 2D MAP-Elites Archive & Parallel Benchmark Driver
    // -------------------------------------------------------------------------
    public static final class MapElitesArchive {
        private final int binsA, binsN;
        private final double minAlpha, maxAlpha, minNorm, maxNorm;
        private final SearchGenome[][] genomes;
        private final double[][] fitnessE;

        public MapElitesArchive(int binsA, int binsN,
                                double minAlpha, double maxAlpha,
                                double minNorm, double maxNorm) {
            this.binsA = binsA; this.binsN = binsN;
            this.minAlpha = minAlpha; this.maxAlpha = maxAlpha;
            this.minNorm = minNorm; this.maxNorm = maxNorm;
            this.genomes = new SearchGenome[binsA][binsN];
            this.fitnessE = new double[binsA][binsN];
            for (double[] row : fitnessE) Arrays.fill(row, -1.0);
        }

        public boolean offer(SearchGenome g, double avgAlpha, double avgNorm, double avgE) {
            int ia = clampInt((int) ((avgAlpha - minAlpha) / (maxAlpha - minAlpha) * binsA), 0, binsA - 1);
            int in = clampInt((int) ((avgNorm - minNorm) / (maxNorm - minNorm) * binsN), 0, binsN - 1);
            if (avgE > fitnessE[ia][in]) {
                fitnessE[ia][in] = avgE;
                genomes[ia][in] = g;
                return true;
            }
            return false;
        }

        public SearchGenome sampleParent(Random rng) {
            int filled = 0;
            for (int i = 0; i < binsA; i++)
                for (int j = 0; j < binsN; j++)
                    if (genomes[i][j] != null) filled++;
            int pick = rng.nextInt(filled);
            for (int i = 0; i < binsA; i++)
                for (int j = 0; j < binsN; j++)
                    if (genomes[i][j] != null && pick-- == 0) return genomes[i][j];
            return SearchGenome.defaultSeed();
        }

        public SearchGenome bestOverall() {
            SearchGenome best = SearchGenome.defaultSeed();
            double bestE = -1.0;
            for (int i = 0; i < binsA; i++)
                for (int j = 0; j < binsN; j++)
                    if (fitnessE[i][j] > bestE) { bestE = fitnessE[i][j]; best = genomes[i][j]; }
            return best;
        }

        public int coverage() {
            int c = 0;
            for (int i = 0; i < binsA; i++)
                for (int j = 0; j < binsN; j++)
                    if (genomes[i][j] != null) c++;
            return c;
        }
    }

    private record SuiteStats(double avgAlpha, double avgNorm, double avgE, double avgResQBits, long ms) {}

    private static SuiteStats evaluateParallel(
            SearchGenome g, BigInteger[] moduli, GnfsPolyScorer.MurphyParams mp) {
        long t0 = System.nanoTime();
        Baselines.BaselineResult[] results = Arrays.stream(moduli)
                .parallel()
                .map(N -> generatePrestZimmermannDeg33(N, g, mp))
                .toArray(Baselines.BaselineResult[]::new);
        long ms = (System.nanoTime() - t0) / 1_000_000L;

        double sumA = 0, sumN = 0, sumE = 0, sumQ = 0;
        for (var r : results) {
            if (r == null || !r.score().valid()) return null;
            sumA += r.score().alphaF() + r.score().alphaG();
            sumN += r.score().logL2F() + r.score().logL2G();
            sumE += r.score().murphyE();
            sumQ += r.score().resQuotient().bitLength();
        }
        int n = moduli.length;
        return new SuiteStats(sumA / n, sumN / n, sumE / n, sumQ / n, ms);
    }

    private static void printHeldOutDetails(
            int bits, BigInteger[] moduli, SearchGenome champ, GnfsPolyScorer.MurphyParams mp) {
        System.out.printf("%n=== HELD-OUT %d-BIT PREST-ZIMMERMANN DEG-(3,3) ===%n", bits);
        System.out.println("  Idx | alpha(f)  alpha(g) | normSum | skew         | resQBits |   Murphy E    | ms");
        System.out.println("  ----+--------------------+---------+--------------+----------+---------------+----");
        double sumA = 0, sumN = 0, sumE = 0;
        for (int i = 0; i < moduli.length; i++) {
            long t0 = System.nanoTime();
            var r = generatePrestZimmermannDeg33(moduli[i], champ, mp);
            long ms = (System.nanoTime() - t0) / 1_000_000L;
            var s = r.score();
            sumA += s.alphaF() + s.alphaG();
            sumN += s.logL2F() + s.logL2G();
            sumE += s.murphyE();
            System.out.printf("  #%02d | %+8.3f  %+8.3f | %7.3f | %12.3e | %8d | %.7e | %3d%n",
                    i, s.alphaF(), s.alphaG(), s.logL2F() + s.logL2G(),
                    s.optSkewness(), s.resQuotient().bitLength(), s.murphyE(), ms);
        }
        int n = moduli.length;
        System.out.printf("  AVG | alphaSum=%+7.3f | normSum=%7.3f | avgE=%.7e%n",
                sumA / n, sumN / n, sumE / n);
    }

    public static void main(String[] args) {
        Random rng = new Random(20261216L);
        GnfsPolyScorer.MurphyParams mp256 = GnfsPolyScorer.MurphyParams.BITS_256;
        GnfsPolyScorer.MurphyParams mp512 = GnfsPolyScorer.MurphyParams.BITS_512;

        BigInteger[] train256 = Baselines.generateBalancedSemiprimes(256, 8, 99991L);
        BigInteger[] test256  = Baselines.generateBalancedSemiprimes(256, 5, 20261215L);
        BigInteger[] test512  = Baselines.generateBalancedSemiprimes(512, 5, 20261215L);

        MapElitesArchive archive = new MapElitesArchive(6, 6, -4.5, 0.5, 70.0, 82.0);
        SearchGenome seed = SearchGenome.defaultSeed();
        SuiteStats seedSt = evaluateParallel(seed, train256, mp256);
        archive.offer(seed, seedSt.avgAlpha(), seedSt.avgNorm(), seedSt.avgE());
        System.out.println("Budget: 24 MAP-Elites gens on 8 training 256-bit N (36 trials/N, top8 alpha); held-out n=5 at 256b & 512b");
        System.out.printf("Seed Prest-Zimm (3,3) [train256, %d ms]: alpha=%+.3f, norm=%.3f, resQBits=%.1f, avgE=%.6e%n",
                seedSt.ms(), seedSt.avgAlpha(), seedSt.avgNorm(), seedSt.avgResQBits(), seedSt.avgE());

        int generations = 24;
        for (int gen = 1; gen <= generations; gen++) {
            SearchGenome cand = archive.sampleParent(rng).mutate(rng);
            SuiteStats st = evaluateParallel(cand, train256, mp256);
            if (st != null && archive.offer(cand, st.avgAlpha(), st.avgNorm(), st.avgE())) {
                System.out.printf("  [Gen %02d, %4d ms] Niche champ (cov=%2d/36): alpha=%+.3f, norm=%.3f, resQ=%.1fb, E=%.6e%n",
                        gen, st.ms(), archive.coverage(), st.avgAlpha(), st.avgNorm(), st.avgResQBits(), st.avgE());
            }
        }

        SearchGenome champ = archive.bestOverall();
        System.out.println("\nBest Evolved Genome: " + champ);

        printHeldOutDetails(256, test256, champ, mp256);
        printHeldOutDetails(512, test512, champ, mp512);
    }
}

