import java.math.BigInteger;
import java.util.Arrays;
import java.util.Comparator;
import java.util.Random;
import java.util.stream.IntStream;

/**
 * Rank3PowerDivisorAudit (JDK 21+, tested on JDK 27)
 *
 * Step 2C (Tier A2-2) audit of Gao-Feng-Hu-Pan (IACR ePrint 2025/1004 / arXiv:2512.19076)
 * rank-3 second-vector power-divisor factoring for N = p^r * q (r in {2, 3, 4}):
 *   - Self-checks: Exact rectangular LLL (U*B_in == B_out, Gram-det invariance, strict norm sort)
 *                  and algebraic identities E_j = g(1 - M_j) == c1*N + c2 + c3 == i* (mod p-1).
 *   - EXP 1:       Blind end-to-end factoring across 180 instances (30 per (r, bits), r in {2,3,4})
 *                  in the worst-case q = Theta(N^{1/2}) band, zero access to p or q, certifying
 *                  v_{r+1} != 0, exact p^r | N, and measured work vs. r^{1/4} * N^{1/(4r)}.
 *   - EXP 2:       Oracle-aided scaling & regime-transition sweep (128b & 160b) across
 *                  alpha = log_N(p^r) in {0.50, 0.55, 0.60, 0.70, 0.80, 0.85, 0.90}, tracking exact crossover
 *                  gamma_hat, c1 != 0 Coppersmith activation rate, and comparison to 1/(4r)
 *                  and the full-Coppersmith bound alpha*(1-alpha)/r.
 */
public final class Rank3PowerDivisorAudit {

    private static final BigInteger ZERO        = BigInteger.ZERO;
    private static final BigInteger ONE         = BigInteger.ONE;
    private static final BigInteger TWO         = BigInteger.TWO;
    private static final BigInteger HUNDRED     = BigInteger.valueOf(100);
    private static final BigInteger NINETY_NINE = BigInteger.valueOf(99);
    private static final double LN2             = Math.log(2.0);

    // -------------------------------------------------------------------------
    // 1. Exact Integral Rectangular LLL + U*B_in == B_out + Norm Sort
    // -------------------------------------------------------------------------
    private record LllResult(BigInteger[][] B, BigInteger[][] U, BigInteger gramDet) {}

    private static LllResult exactIntLLL(BigInteger[][] basisIn) {
        int n = basisIn.length;
        int m = basisIn[0].length;
        BigInteger[][] B = new BigInteger[n][m];
        BigInteger[][] U = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            System.arraycopy(basisIn[i], 0, B[i], 0, m);
            Arrays.fill(U[i], ZERO);
            U[i][i] = ONE;
        }

        BigInteger[] d = new BigInteger[n + 1];
        BigInteger[][] lam = new BigInteger[n + 1][n + 1];
        d[0] = ONE;

        for (int i = 1; i <= n; i++) {
            for (int j = 1; j <= i; j++) {
                BigInteger u = dot(B[i - 1], B[j - 1]);
                for (int r = 1; r < j; r++) {
                    u = divideExact(d[r].multiply(u).subtract(lam[i][r].multiply(lam[j][r])), d[r - 1]);
                }
                if (j < i) lam[i][j] = u;
                else d[i] = u;
            }
        }
        BigInteger initDet = d[n];

        int k = 2;
        while (k <= n) {
            sizeReduce(B, U, d, lam, k, k - 1);
            BigInteger lambda = lam[k][k - 1];
            BigInteger lhs = HUNDRED.multiply(d[k].multiply(d[k - 2]).add(lambda.multiply(lambda)));
            BigInteger rhs = NINETY_NINE.multiply(d[k - 1].multiply(d[k - 1]));

            if (lhs.compareTo(rhs) < 0) {
                BigInteger[] tmpB = B[k - 1]; B[k - 1] = B[k - 2]; B[k - 2] = tmpB;
                BigInteger[] tmpU = U[k - 1]; U[k - 1] = U[k - 2]; U[k - 2] = tmpU;
                for (int j = 1; j <= k - 2; j++) {
                    BigInteger t = lam[k][j]; lam[k][j] = lam[k - 1][j]; lam[k - 1][j] = t;
                }
                BigInteger bNew = divideExact(d[k - 2].multiply(d[k]).add(lambda.multiply(lambda)), d[k - 1]);
                for (int i = k + 1; i <= n; i++) {
                    BigInteger oldKm1 = lam[i][k - 1];
                    BigInteger oldK   = lam[i][k];
                    lam[i][k - 1] = divideExact(d[k - 2].multiply(oldK).add(lambda.multiply(oldKm1)), d[k - 1]);
                    lam[i][k]     = divideExact(d[k].multiply(oldKm1).subtract(lambda.multiply(oldK)), d[k - 1]);
                }
                d[k - 1] = bNew;
                k = Math.max(k - 1, 2);
            } else {
                for (int l = k - 2; l >= 1; l--) sizeReduce(B, U, d, lam, k, l);
                k++;
            }
        }

        if (!exactGramDet(B).equals(initDet)) throw new AssertionError("LLL recomputed Gram determinant broken!");
        if (!exactSquareDet(U).abs().equals(BigInteger.ONE)) throw new AssertionError("LLL |det(U)| != 1!");

        Integer[] order = new Integer[n];
        BigInteger[] sqNorms = new BigInteger[n];
        for (int i = 0; i < n; i++) {
            order[i] = i;
            sqNorms[i] = dot(B[i], B[i]);
        }
        Arrays.sort(order, Comparator.comparing(idx -> sqNorms[idx]));

        BigInteger[][] sortedB = new BigInteger[n][m];
        BigInteger[][] sortedU = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            sortedB[i] = B[order[i]];
            sortedU[i] = U[order[i]];
        }

        for (int i = 0; i < n; i++) {
            for (int c = 0; c < m; c++) {
                BigInteger acc = ZERO;
                for (int j = 0; j < n; j++) {
                    if (sortedU[i][j].signum() != 0 && basisIn[j][c].signum() != 0) {
                        acc = acc.add(sortedU[i][j].multiply(basisIn[j][c]));
                    }
                }
                if (!acc.equals(sortedB[i][c])) {
                    throw new AssertionError("Unimodular identity U * B_in == B_out failed!");
                }
            }
        }
        return new LllResult(sortedB, sortedU, d[n]);
    }

    private static void sizeReduce(
            BigInteger[][] B, BigInteger[][] U, BigInteger[] d, BigInteger[][] lam, int k, int l) {
        if (lam[k][l].abs().shiftLeft(1).compareTo(d[l]) > 0) {
            BigInteger q = roundedDiv(lam[k][l], d[l]);
            for (int c = 0; c < B[0].length; c++) B[k - 1][c] = B[k - 1][c].subtract(q.multiply(B[l - 1][c]));
            for (int c = 0; c < U.length; c++)    U[k - 1][c] = U[k - 1][c].subtract(q.multiply(U[l - 1][c]));
            lam[k][l] = lam[k][l].subtract(q.multiply(d[l]));
            for (int j = 1; j < l; j++) lam[k][j] = lam[k][j].subtract(q.multiply(lam[l][j]));
        }
    }

    // -------------------------------------------------------------------------
    // 2. Rank-3 Power-Divisor Lattice in Z^{r+2} (GFHP IACR 2025/1004)
    // -------------------------------------------------------------------------
    private record PowerStep(
            BigInteger[] coeffs, BigInteger c1, BigInteger c2, BigInteger c3,
            BigInteger E, BigInteger l1Norm, int chosenVecIdx
    ) {}

    private static BigInteger[][] buildPowerRank3Basis(BigInteger N, BigInteger Mj, BigInteger X, int r) {
        int dim = r + 2;
        BigInteger[][] basis = new BigInteger[3][dim];
        for (int row = 0; row < 3; row++) Arrays.fill(basis[row], ZERO);

        BigInteger[] mPows = new BigInteger[r + 2];
        BigInteger[] xPows = new BigInteger[r + 2];
        mPows[0] = ONE; xPows[0] = ONE;
        for (int l = 1; l <= r + 1; l++) {
            mPows[l] = mPows[l - 1].multiply(Mj);
            xPows[l] = xPows[l - 1].multiply(X);
        }

        // Row 0: (N, 0, ..., 0)
        basis[0][0] = N;
        // Row 1: coeff_X((M_j + x)^r)
        for (int l = 0; l <= r; l++) {
            basis[1][l] = BigInteger.valueOf(binom(r, l)).multiply(mPows[r - l]).multiply(xPows[l]);
        }
        // Row 2: coeff_X((M_j + x)^{r+1})
        for (int l = 0; l <= r + 1; l++) {
            basis[2][l] = BigInteger.valueOf(binom(r + 1, l)).multiply(mPows[r + 1 - l]).multiply(xPows[l]);
        }
        return basis;
    }

    private static PowerStep solvePowerRank3(BigInteger N, BigInteger Mj, BigInteger X, int r) {
        int dim = r + 2;
        BigInteger[][] basis = buildPowerRank3Basis(N, Mj, X, r);
        LllResult lll = exactIntLLL(basis);

        // Canonical GFHP choice: second reduced vector red[1], falling back to red[0] only if
        // Coppersmith reduction already pushed a non-trivial v_{r+1} != 0 vector ahead of b_2.
        int pick = (lll.B()[1][r + 1].signum() != 0) ? 1
                : (lll.B()[0][r + 1].signum() != 0) ? 0
                : (lll.B()[2][r + 1].signum() != 0) ? 2 : -1;
        if (pick == -1) throw new AssertionError("No vector in rank-3 basis has v_{r+1} != 0!");

        BigInteger[] v = lll.B()[pick];
        BigInteger[] u = lll.U()[pick];
        BigInteger[] coeffs = new BigInteger[dim];
        BigInteger xPow = ONE;
        BigInteger l1 = ZERO;
        for (int l = 0; l < dim; l++) {
            coeffs[l] = divideExact(v[l], xPow);
            l1 = l1.add(v[l].abs());
            xPow = xPow.multiply(X);
        }
        BigInteger c1 = u[0], c2 = u[1], c3 = u[2];
        if (!coeffs[r + 1].equals(c3)) throw new AssertionError("v_{r+1} != c3 invariant failed!");

        // Certify E = g(1 - M_j) == c1*N + c2 + c3 identically
        BigInteger oneMinusM = ONE.subtract(Mj);
        BigInteger ePoly = ZERO, omPow = ONE;
        for (int l = 0; l < dim; l++) {
            ePoly = ePoly.add(coeffs[l].multiply(omPow));
            omPow = omPow.multiply(oneMinusM);
        }
        BigInteger eComb = c1.multiply(N).add(c2).add(c3);
        if (!ePoly.equals(eComb)) throw new AssertionError("Exponent identity g(1 - M_j) != c1*N + c2 + c3!");

        return new PowerStep(coeffs, c1, c2, c3, ePoly, l1, pick);
    }

    // -------------------------------------------------------------------------
    // 3. Blind End-to-End Power-Divisor Factorer (Zero Access to p or q)
    // -------------------------------------------------------------------------
    private record BlindPowerResult(
            BigInteger pFound, int L, int kMax, int fmeWorkProxy,
            int basesTried, long actualModMuls, long actualGcds,
            int vec1Hits, int c1ActiveHits, long ms
    , String channel) {}

    private static long countModPowMuls(BigInteger exp) {
        BigInteger e = exp.abs();
        if (e.signum() == 0 || e.equals(ONE)) return 0L;
        return (long) (e.bitLength() - 1) + (e.bitCount() - 1);
    }

    /**
     * Strictly blind factorer for N = p^r * q in the worst-case q in [0.5*sqrt(N), 2*sqrt(N)] band.
     * Receives ONLY public (N, r).
     */
    private static BlindPowerResult blindFactorPowerDivisor(BigInteger N, int r) {
        long t0 = System.nanoTime();
        BigInteger sqrtN = N.sqrt();
        BigInteger qMinPub = sqrtN.shiftRight(1).max(ONE);
        BigInteger qMaxPub = sqrtN.shiftLeft(1);

        BigInteger pMin = nthRootFloor(N.divide(qMaxPub), r).max(TWO);
        BigInteger pMax = nthRootCeil(N.divide(qMinPub), r);
        BigInteger span = pMax.subtract(pMin).max(TWO);

        // Balance L giant steps against K ~ X = span / (2L) baby steps => L ~ sqrt(span / 2)
        double spanD = span.doubleValue();
        if (!Double.isFinite(spanD)) throw new AssertionError("Power-divisor search span exceeds double range");
        int L = Math.max(2, (int) Math.round(Math.sqrt(spanD / 2.0)));
        BigInteger twoL = BigInteger.valueOf(2L * L);
        BigInteger X = span.add(twoL).subtract(ONE).divide(twoL).max(ONE);

        BigInteger[] giantE = new BigInteger[L];
        int kMax = 1;
        int vec1Hits = 0, c1ActiveHits = 0;

        for (int j = 0; j < L; j++) {
            BigInteger Mj = pMin.add(X.multiply(BigInteger.valueOf(2L * j + 1L)));
            if (Mj.compareTo(pMax) > 0) Mj = pMax;
            PowerStep st = solvePowerRank3(N, Mj, X, r);
            if (st.chosenVecIdx() == 1) vec1Hits++;
            if (st.c1().signum() != 0) c1ActiveHits++;
            giantE[j] = st.E();

            BigInteger loP = Mj.subtract(X).max(pMin);
            int kj = st.l1Norm().divide(loP.pow(r)).intValueExact() + 1;
            if (kj > kMax) kMax = kj;
        }

        int totalBaby = 2 * kMax + 1;
        int fmeWorkProxy = L + totalBaby;
        int basesTried = 0;
        long actualModMuls = 0L;
        long[] gcdAcc = {0L};

        for (int aBase : new int[]{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
            basesTried++;
            BigInteger alpha = BigInteger.valueOf(aBase);
            BigInteger g0 = alpha.gcd(N);
            gcdAcc[0]++;
            if (g0.compareTo(ONE) > 0 && g0.compareTo(N) < 0) {
                BigInteger pExt = extractPrimePowerBase(g0, N, r, gcdAcc);
                if (pExt != null) {
                    return new BlindPowerResult(pExt, L, kMax, fmeWorkProxy, basesTried, actualModMuls, gcdAcc[0],
                            vec1Hits, c1ActiveHits, (System.nanoTime() - t0) / 1_000_000L, "BASE-GCD");
                }
            }
            if (!g0.equals(ONE)) continue;

            BigInteger alphaInv = alpha.modInverse(N);
            BigInteger[] baby = new BigInteger[totalBaby];
            baby[kMax] = ONE;
            BigInteger curP = ONE, curN = ONE;
            for (int i = 1; i <= kMax; i++) {
                curP = curP.multiply(alpha).mod(N);
                curN = curN.multiply(alphaInv).mod(N);
                actualModMuls += 2;
                baby[kMax + i] = curP;
                baby[kMax - i] = curN;
            }

            for (int j = 0; j < L; j++) {
                BigInteger E = giantE[j];
                BigInteger yj = (E.signum() >= 0) ? alpha.modPow(E, N) : alphaInv.modPow(E.negate(), N);
                actualModMuls += countModPowMuls(E);
                BigInteger prod = ONE;
                boolean sawZero = false;
                for (int bi = 0; bi < totalBaby; bi++) {
                    BigInteger diff = yj.subtract(baby[bi]);
                    if (diff.signum() == 0) { sawZero = true; continue; }
                    prod = prod.multiply(diff).mod(N);
                    actualModMuls++;
                }
                BigInteger g = prod.gcd(N);
                gcdAcc[0]++;
                if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) {
                    BigInteger pExt = extractPrimePowerBase(g, N, r, gcdAcc);
                    if (pExt != null) {
                        return new BlindPowerResult(pExt, L, kMax, fmeWorkProxy, basesTried, actualModMuls, gcdAcc[0],
                                vec1Hits, c1ActiveHits, (System.nanoTime() - t0) / 1_000_000L, "BSGS");
                    }
                }
                if (g.equals(N) || sawZero) {
                    for (int bi = 0; bi < totalBaby; bi++) {
                        BigInteger d = yj.subtract(baby[bi]).gcd(N);
                        gcdAcc[0]++;
                        if (d.compareTo(ONE) > 0 && d.compareTo(N) < 0) {
                            BigInteger pExt = extractPrimePowerBase(d, N, r, gcdAcc);
                            if (pExt != null) {
                                return new BlindPowerResult(pExt, L, kMax, fmeWorkProxy, basesTried, actualModMuls, gcdAcc[0],
                                        vec1Hits, c1ActiveHits, (System.nanoTime() - t0) / 1_000_000L, "BSGS");
                            }
                        }
                    }
                }
            }
        }
        throw new AssertionError("Blind power-divisor factorer failed to recover p for r=" + r + ", N=" + N);
    }

    /** Deterministically extracts p (with p^r | N) from any nontrivial divisor g of N = p^r * q. */
    private static BigInteger extractPrimePowerBase(BigInteger g, BigInteger N, int r, long[] gcdAcc) {
        BigInteger h = N.divide(g);
        BigInteger gh = g.gcd(h);
        gcdAcc[0]++;
        BigInteger[] cands = {g, h, gh};
        for (BigInteger c : cands) {
            if (c.compareTo(ONE) <= 0 || c.equals(N)) continue;
            for (int k = 1; k <= r; k++) {
                BigInteger root = (k == 1) ? c : nthRootFloor(c, k);
                if (root.compareTo(ONE) <= 0) continue;
                if (k == 1 || root.pow(k).equals(c)) {
                    if (N.remainder(root.pow(r)).signum() == 0) return root;
                }
            }
        }
        return null;
    }

    private static void runExp1BlindPowerFactoring() {
        System.out.println("=== EXP 1: Blind End-to-End GFHP Rank-3 Power-Divisor Factoring (N = p^r * q, q ~ N^{1/2}, Zero Oracle) ===");
        System.out.println("  (30 blinded instances per (r, bits) = 180 total; exact p^r | N & v_{r+1} != 0 certified on every interval)");
        System.out.println("  (Reports BOTH FME/BSGS proxy L+(2kMax+1) AND binary-ladder modeled ModMuls & full GCDs incl. extraction; asserts 0 BASE-GCD hits)");
        System.out.println("  r | Bits | Solved |  Avg L  | Avg kMax | FME Proxy | Proxy/(r^.25*N^(1/4r)) | Bases | Avg ModMuls | Avg GCDs | v2-pick | Avg ms | Check");
        System.out.println("  --+------+--------+---------+----------+-----------+------------------------+-------+-------------+----------+---------+--------+-------");

        int[][] configs = {
                {2, 64}, {2, 80},
                {3, 72}, {3, 96},
                {4, 80}, {4, 112}
        };
        int trials = 30;

        for (int[] cfg : configs) {
            final int fr = cfg[0];
            final int fBits = cfg[1];
            double normScale = Math.pow(fr, 0.25) * Math.pow(2.0, (fBits - 0.5) / (4.0 * fr));

            BlindPowerResult[] res = IntStream.range(0, trials).parallel().mapToObj(idx -> {
                Random rng = new Random(20261217L + fr * 10007L + fBits * 997L + idx * 7919L);
                BigInteger[] pq = generateWorstCasePowerPair(fBits, fr, rng);
                BigInteger p = pq[0], q = pq[1];
                BigInteger N = p.pow(fr).multiply(q);

                BlindPowerResult out = blindFactorPowerDivisor(N, fr);
                if (!out.pFound().equals(p)) {
                    throw new AssertionError("Wrong p recovered! Expected " + p + ", got " + out.pFound());
                }
                BigInteger[] qr = N.divideAndRemainder(p.pow(fr));
                if (qr[1].signum() != 0 || !qr[0].equals(q)) {
                    throw new AssertionError("Exact N = p^r * q certification failed!");
                }
                return out;
            }).toArray(BlindPowerResult[]::new);

            double sL = 0, sK = 0, sW = 0, sB = 0, sM = 0, sG = 0, sMs = 0;
            long totalInt = 0, totalV2 = 0;
            for (BlindPowerResult r0 : res) {
                if (!"BSGS".equals(r0.channel())) throw new AssertionError("Unexpected non-BSGS channel: " + r0.channel());
                sL += r0.L(); sK += r0.kMax(); sW += r0.fmeWorkProxy();
                sB += r0.basesTried(); sM += r0.actualModMuls(); sG += r0.actualGcds();
                sMs += r0.ms(); totalInt += r0.L(); totalV2 += r0.vec1Hits();
            }
            System.out.printf("  %d | %3db | %2d/%2d  | %7.1f |  %7.1f |  %8.1f |         %.3fx         | %5.2f | %11.0f | %8.1f | %5.1f%%  | %6.1f | [PASS]%n",
                    fr, fBits, trials, trials, sL / trials, sK / trials, sW / trials,
                    (sW / trials) / normScale, sB / trials, sM / trials, sG / trials,
                    100.0 * totalV2 / totalInt, sMs / trials);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 4. EXP 2: Scaling & Regime-Transition Sweep (128b & 160b, alpha = log_N(p^r))
    // -------------------------------------------------------------------------
    private static double bisectValidated(
            double lo, double hi, java.util.function.DoublePredicate tooLargeAtGamma) {
        if (!tooLargeAtGamma.test(lo) || tooLargeAtGamma.test(hi)) {
            throw new AssertionError("Bisection bracket validation failed on [" + lo + ", " + hi + "]");
        }
        for (int iter = 0; iter < 24; iter++) {
            double mid = 0.5 * (lo + hi);
            if (tooLargeAtGamma.test(mid)) lo = mid;
            else hi = mid;
        }
        return 0.5 * (lo + hi);
    }

    private static void runExp2RegimeTransitionAudit() {
        System.out.println("\n=== EXP 2 (Oracle-Aided): Rank-3 Power-Divisor Scaling & Coppersmith Activation Sweep (128b & 160b) ===");
        System.out.println("  (20 independent N = p^r * q per cell; alpha = log_N(p^r); compares rank-3 gamma_hat vs. BSGS alpha/(2r),");
        System.out.println("   rank-3 Coppersmith branch (1 - alpha*(1-1/r))/5, and high-dim Coppersmith alpha*(1-alpha)/r)");
        System.out.println("  r | Bits | alpha | Med gamma | Min / Max gamma | BSGS a/(2r) | R3-Th | HD-Copp | c1!=0 |  ms | Check");
        System.out.println("  --+------+-------+-----------+-----------------+-------------+-------+---------+-------+-----+-------");

        int numN = 20;
        double[] alphas = {0.50, 0.55, 0.60, 0.70, 0.80, 0.85, 0.90};

        for (int r : new int[]{2, 3, 4}) {
            final int fr = r;
            for (int bits : new int[]{128, 160}) {
                final int fBits = bits;
                for (double alpha : alphas) {
                    final double fAlpha = alpha;
                    long t0 = System.nanoTime();

                    double[][] res = IntStream.range(0, numN).parallel().mapToObj(idx -> {
                        Random rng = new Random(99991L + fr * 10007L + fBits * 997L
                                + Double.hashCode(fAlpha) * 313L + idx * 7919L);
                        BigInteger[] pq = generateAlphaPowerPair(fBits, fr, fAlpha, rng);
                        BigInteger p = pq[0], q = pq[1];
                        BigInteger pr = p.pow(fr);
                        BigInteger N = pr.multiply(q);
                        BigInteger pm1 = p.subtract(ONE);

                        double gMax = Math.min(0.45, fAlpha / fr);
                        double gam = bisectValidated(0.005, gMax, mid -> {
                            BigInteger L = bigPowFraction(N, mid).max(TWO);
                            BigInteger X = p.divide(L.shiftLeft(1)).max(ONE);
                            BigInteger Mj = p.subtract(X.divide(BigInteger.valueOf(3)));
                            PowerStep st = solvePowerRank3(N, Mj, X, fr);
                            // Exact certification of p^r | g(p - Mj) and E == i* (mod p-1)
                            BigInteger x0 = p.subtract(Mj);
                            BigInteger gx0 = ZERO, x0Pow = ONE;
                            for (int l = 0; l <= fr + 1; l++) {
                                gx0 = gx0.add(st.coeffs()[l].multiply(x0Pow));
                                x0Pow = x0Pow.multiply(x0);
                            }
                            BigInteger iStar = divideExact(gx0, pr);
                            if (st.E().subtract(iStar).mod(pm1).signum() != 0) {
                                throw new AssertionError("Exponent congruence E == i* (mod p-1) failed!");
                            }
                            BigInteger kBound = st.l1Norm().divide(pr).add(ONE);
                            if (iStar.abs().compareTo(kBound) > 0) {
                                throw new AssertionError("|i*| > kBound!");
                            }
                            return kBound.compareTo(L) > 0;
                        });

                        // Check whether c1 != 0 (Coppersmith b_1 = N active) at the converged crossover
                        BigInteger Lc = bigPowFraction(N, gam).max(TWO);
                        BigInteger Xc = p.divide(Lc.shiftLeft(1)).max(ONE);
                        BigInteger Mjc = p.subtract(Xc.divide(BigInteger.valueOf(3)));
                        PowerStep stc = solvePowerRank3(N, Mjc, Xc, fr);
                        return new double[]{gam, (stc.c1().signum() != 0) ? 1.0 : 0.0};
                    }).toArray(double[][]::new);
                    long ms = (System.nanoTime() - t0) / 1_000_000L;

                    double[] gs = new double[numN];
                    int c1Act = 0;
                    for (int i = 0; i < numN; i++) {
                        gs[i] = res[i][0];
                        if (res[i][1] > 0.5) c1Act++;
                    }
                    Arrays.sort(gs);
                    double bsgsTh = fAlpha / (2.0 * fr);
                    double r3Copp = (1.0 - fAlpha * (1.0 - 1.0 / fr)) / 5.0;
                    double r3Th = Math.min(bsgsTh, r3Copp);
                    double hdCopp = fAlpha * (1.0 - fAlpha) / fr;

                    System.out.printf("  %d | %3db |  %.2f |  %.4f   | %.4f / %.4f |   %.4f    | %.4f|  %.4f | %2d/%2d |%4d | [CERT]%n",
                            fr, fBits, fAlpha, gs[numN / 2], gs[0], gs[numN - 1],
                            bsgsTh, r3Th, hdCopp, c1Act, numN, ms);
                    System.out.flush();
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // 5. Generators, Math Helpers & Self-Checks
    // -------------------------------------------------------------------------
    private static BigInteger[] generateWorstCasePowerPair(int totalBits, int r, Random rng) {
        int qBits = totalBits / 2;
        int pBits = Math.max(6, (totalBits - qBits) / r);
        while (true) {
            BigInteger p = BigInteger.probablePrime(pBits, rng);
            BigInteger pr = p.pow(r);
            BigInteger qLo = pr.multiply(BigInteger.valueOf(3)).divide(BigInteger.valueOf(4));
            BigInteger qHi = pr.multiply(BigInteger.valueOf(4)).divide(BigInteger.valueOf(3));
            BigInteger span = qHi.subtract(qLo);
            if (span.compareTo(BigInteger.valueOf(16)) < 0) continue;
            BigInteger cand = qLo.add(new BigInteger(span.bitLength(), rng).mod(span)).setBit(0);
            BigInteger q = cand.nextProbablePrime();
            if (q.compareTo(qHi) > 0 || q.equals(p)) continue;
            BigInteger N = pr.multiply(q);
            BigInteger sqrtN = N.sqrt();
            if (q.compareTo(sqrtN.shiftRight(1)) >= 0 && q.compareTo(sqrtN.shiftLeft(1)) <= 0) {
                return new BigInteger[]{p, q};
            }
        }
    }

    private static BigInteger[] generateAlphaPowerPair(int totalBits, int r, double alpha, Random rng) {
        int pBits = Math.max(8, (int) Math.round((totalBits * alpha) / r));
        int qBits = Math.max(8, totalBits - r * pBits);
        while (true) {
            BigInteger p = BigInteger.probablePrime(pBits, rng);
            BigInteger q = BigInteger.probablePrime(qBits, rng);
            if (p.equals(q)) continue;
            BigInteger N = p.pow(r).multiply(q);
            double realAlpha = (r * logBig(p)) / logBig(N);
            if (Math.abs(realAlpha - alpha) <= 0.015) return new BigInteger[]{p, q};
        }
    }

    private static void runSelfChecks() {
        Random rng = new Random(123456L);
        for (int r : new int[]{2, 3, 4}) {
            BigInteger[] pq = generateWorstCasePowerPair(64, r, rng);
            BigInteger p = pq[0], q = pq[1], pr = p.pow(r), N = pr.multiply(q);
            BigInteger X = BigInteger.valueOf(32);
            BigInteger Mj = p.subtract(BigInteger.valueOf(11));
            PowerStep st = solvePowerRank3(N, Mj, X, r);
            BigInteger x0 = p.subtract(Mj);
            BigInteger gx0 = ZERO, xPow = ONE;
            for (int l = 0; l <= r + 1; l++) {
                gx0 = gx0.add(st.coeffs()[l].multiply(xPow));
                xPow = xPow.multiply(x0);
            }
            BigInteger iStar = divideExact(gx0, pr);
            if (st.E().subtract(iStar).mod(p.subtract(ONE)).signum() != 0) {
                throw new AssertionError("Self-check congruence failed for r=" + r);
            }
        }
        System.out.println("Self-checks: Rectangular rank-3 LLL (U*B_in == B_out, Gram-det, r=2,3,4) & exponent identities [PASS]\n");
        System.out.flush();
    }

    private static long binom(int n, int k) {
        if (k < 0 || k > n) return 0;
        long r = 1;
        for (int i = 1; i <= Math.min(k, n - k); i++) r = r * (n - i + 1) / i;
        return r;
    }

    private static BigInteger dot(BigInteger[] a, BigInteger[] b) {
        BigInteger acc = ZERO;
        for (int i = 0; i < a.length; i++) {
            if (a[i].signum() != 0 && b[i].signum() != 0) acc = acc.add(a[i].multiply(b[i]));
        }
        return acc;
    }

    private static BigInteger roundedDiv(BigInteger num, BigInteger den) {
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        BigInteger half = den.shiftRight(1);
        return (num.signum() >= 0) ? num.add(half).divide(den) : num.subtract(half).divide(den);
    }

    private static BigInteger divideExact(BigInteger num, BigInteger den) {
        BigInteger[] qr = num.divideAndRemainder(den);
        if (qr[1].signum() != 0) throw new AssertionError("Exact division failed");
        return qr[0];
    }

    private static BigInteger nthRootFloor(BigInteger n, int k) {
        if (n.signum() <= 0) return ZERO;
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

    private static BigInteger nthRootCeil(BigInteger n, int k) {
        BigInteger f = nthRootFloor(n, k);
        return (f.pow(k).compareTo(n) < 0) ? f.add(ONE) : f;
    }

    private static double logBig(BigInteger x) {
        BigInteger a = x.abs();
        if (a.signum() == 0) return 0.0;
        int sh = Math.max(0, a.bitLength() - 53);
        return Math.log(a.shiftRight(sh).doubleValue()) + sh * LN2;
    }

    private static BigInteger bigPowFraction(BigInteger base, double exp) {
        double log2Val = (logBig(base) / LN2) * exp;
        int shift = Math.max(0, (int) Math.floor(log2Val) - 50);
        double mant = Math.pow(2.0, log2Val - shift);
        return BigInteger.valueOf(Math.max(1L, Math.round(mant))).shiftLeft(shift);
    }

    public static void main(String[] args) {
        runSelfChecks();
        runExp1BlindPowerFactoring();
        runExp2RegimeTransitionAudit();
    }

    // Recomputed exact Gram determinant & pivoted Bareiss determinant (non-vacuous LLL verification)
    private static BigInteger exactGramDet(BigInteger[][] B) {
        int n = B.length;
        BigInteger[][] G = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            for (int j = i; j < n; j++) {
                BigInteger v = dot(B[i], B[j]);
                G[i][j] = v;
                G[j][i] = v;
            }
        }
        return exactSquareDet(G);
    }

    private static BigInteger exactSquareDet(BigInteger[][] M) {
        int n = M.length;
        BigInteger[][] a = new BigInteger[n][n];
        for (int i = 0; i < n; i++) System.arraycopy(M[i], 0, a[i], 0, n);
        BigInteger prevPivot = BigInteger.ONE;
        int sign = 1;
        for (int k = 0; k < n - 1; k++) {
            int piv = k;
            while (piv < n && a[piv][k].signum() == 0) piv++;
            if (piv == n) return BigInteger.ZERO;
            if (piv != k) {
                BigInteger[] tmp = a[k]; a[k] = a[piv]; a[piv] = tmp;
                sign = -sign;
            }
            BigInteger akk = a[k][k];
            for (int i = k + 1; i < n; i++) {
                for (int j = k + 1; j < n; j++) {
                    BigInteger num = a[i][j].multiply(akk).subtract(a[i][k].multiply(a[k][j]));
                    a[i][j] = divideExact(num, prevPivot);
                }
            }
            prevPivot = akk;
        }
        BigInteger det = a[n - 1][n - 1];
        return (sign < 0) ? det.negate() : det;
    }
}
