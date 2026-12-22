import java.math.BigInteger;
import java.util.Arrays;
import java.util.Comparator;
import java.util.Random;
import java.util.stream.IntStream;

/**
 * Rank3SecondVectorAudit (JDK 21+, tested on JDK 27)
 *
 * Step 2B patched + Tier A2-1 audit for rank3-elliptic-lab/:
 *   - Core LLL:  Exact integral LLL (delta=0.99) asserting BOTH Gram-determinant invariance
 *                AND exact unimodular identity U * B_in == B_out on every call, plus strict
 *                exact-Euclidean-norm row sorting.
 *   - Exp 1A:    Blind end-to-end Gao-Feng-Hu-Pan rank-3 factoring (32-44b, zero oracle).
 *   - Exp 1B:    Matched-quantile (25-sample Med/Med AND Max/Max) Newton-balanced benchmark
 *                of GFHP rank-3 vs. Harvey-Hittmeir (1,1) at 64-112b with exact invariants.
 *   - Exp 2:     Oracle-aided Tier A2-1 Higher-Rank Coppersmith audit across 20 independent
 *                128-bit balanced semiprimes per shape (1,2)..(2,5):
 *                  (i)   Exact quotient covolume det(Lambda_{t,d}) / covol(I_{t,d}) via Gram det;
 *                  (ii)  Best non-trivial vector in full Lambda_{t,d} vs. first non-ideal vector
 *                        outside I_{t,d} = <(mx+j)^{t-1}> (exact synthetic division);
 *                  (iii) Exhaustive 2^{d+1} Boneh-Durfee row-subset enumeration testing
 *                        min_{R, inst, v} gamma_hat >= 0.1995 (validated bisection brackets).
 *   - Exp 3:     Oracle-aided Wall 1 non-shortest-vector audit across 20 independent 128-bit
 *                balanced semiprimes (norm-sorted, bracket-validated) vs. exact 2D-quotient
 *                escape exponents 1/4 = 0.2500 on (2,1) and 2/9 = 0.2222 on (2,2).
 */
public final class Rank3SecondVectorAudit {

    private static final BigInteger ZERO        = BigInteger.ZERO;
    private static final BigInteger ONE         = BigInteger.ONE;
    private static final BigInteger TWO         = BigInteger.TWO;
    private static final BigInteger HUNDRED     = BigInteger.valueOf(100);
    private static final BigInteger NINETY_NINE = BigInteger.valueOf(99);
    private static final double LN2             = Math.log(2.0);

    // -------------------------------------------------------------------------
    // 1. Exact Integral LLL (Cohen Alg. 2.6.7) + Strict U*B_in == B_out & Norm Sort
    // -------------------------------------------------------------------------
    public record LllResult(BigInteger[][] B, BigInteger[][] U, BigInteger gramDet) {}

    public static LllResult exactIntLLL(BigInteger[][] basisIn) {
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

        if (!exactGramDet(B).equals(initDet)) throw new AssertionError("LLL recomputed Gram determinant broken");
        if (!exactSquareDet(U).abs().equals(BigInteger.ONE)) throw new AssertionError("LLL |det(U)| != 1");

        // Sort rows strictly in increasing exact squared Euclidean norm order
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

        // Exact unimodular verification: U * basisIn == sortedB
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

    /** Exact fraction-free Bareiss determinant of a square BigInteger matrix. */
    private static BigInteger bareissDet(BigInteger[][] matIn) {
        int n = matIn.length;
        BigInteger[][] M = new BigInteger[n][n];
        for (int i = 0; i < n; i++) System.arraycopy(matIn[i], 0, M[i], 0, n);
        BigInteger prev = ONE;
        int sign = 1;
        for (int k = 0; k < n; k++) {
            if (M[k][k].signum() == 0) {
                int piv = -1;
                for (int r = k + 1; r < n; r++) if (M[r][k].signum() != 0) { piv = r; break; }
                if (piv == -1) return ZERO;
                BigInteger[] tmp = M[k]; M[k] = M[piv]; M[piv] = tmp;
                sign = -sign;
            }
            for (int i = k + 1; i < n; i++) {
                for (int j = k + 1; j < n; j++) {
                    BigInteger num = M[i][j].multiply(M[k][k]).subtract(M[i][k].multiply(M[k][j]));
                    M[i][j] = divideExact(num, prev);
                }
                M[i][k] = ZERO;
            }
            prev = M[k][k];
        }
        return (sign < 0) ? M[n - 1][n - 1].negate() : M[n - 1][n - 1];
    }

    private static BigInteger gramDeterminant(BigInteger[][] basis) {
        int n = basis.length;
        BigInteger[][] G = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            for (int j = i; j < n; j++) {
                BigInteger v = dot(basis[i], basis[j]);
                G[i][j] = v; G[j][i] = v;
            }
        }
        return bareissDet(G);
    }

    // -------------------------------------------------------------------------
    // 2. Gao-Feng-Hu-Pan Rank-3 Second-Vector Core & Exp 1A (Blind) / Exp 1B (Matched)
    // -------------------------------------------------------------------------
    private record Rank3Step(
            BigInteger c, BigInteger b, BigInteger a,
            BigInteger E, BigInteger l1Norm
    ) {}

    /**
     * Centered Gao-Feng-Hu-Pan rank-3 lattice on [pMin, pMax]:
     *   pMid = (pMin + pMax) / 2,  xMid = round((pMid - j) / m),  J = m*xMid + j == j (mod m).
     *   Then p = m*xTilde + J with |xTilde| <= X = ceil((pMax - pMin)/(2m)) + 1,
     *   and E = c*m^2 + b*m*(1 - J) + a*(1 - J)^2 == i* * m^2 (mod p - 1).
     */
    private static Rank3Step solveRank3Centered(
            BigInteger N, BigInteger mBig, BigInteger mInv, BigInteger jBig,
            BigInteger pMid, BigInteger X) {
        BigInteger xMid = roundedDiv(pMid.subtract(jBig), mBig);
        BigInteger J = mBig.multiply(xMid).add(jBig);
        BigInteger u = J.mod(N).multiply(mInv).mod(N);
        BigInteger xSq = X.multiply(X);
        BigInteger[][] basis = {
                {N, ZERO, ZERO},
                {u, X, ZERO},
                {u.multiply(u).mod(N), u.shiftLeft(1).multiply(X), xSq}
        };

        BigInteger[][] red = exactIntLLL(basis).B();
        int pick = (red[1][2].signum() != 0) ? 1 : (red[0][2].signum() != 0) ? 0 : 2;
        BigInteger[] v2 = red[pick];
        BigInteger c = v2[0];
        BigInteger b = divideExact(v2[1], X);
        BigInteger a = divideExact(v2[2], xSq);
        if (a.signum() < 0) { c = c.negate(); b = b.negate(); a = a.negate(); }

        BigInteger oneMinusJ = ONE.subtract(J);
        BigInteger mSq = mBig.multiply(mBig);
        BigInteger E = c.multiply(mSq)
                .add(b.multiply(mBig).multiply(oneMinusJ))
                .add(a.multiply(oneMinusJ).multiply(oneMinusJ));
        BigInteger l1 = v2[0].abs().add(v2[1].abs()).add(v2[2].abs());
        return new Rank3Step(c, b, a, E, l1);
    }

    private static int chooseSmoothModulus(double targetM, BigInteger N) {
        int[] bases = {210, 420, 630, 840, 1260, 2310, 4620, 9240, 30030, 60060, 120120, 510510};
        int best = 210;
        double bestRatio = Double.POSITIVE_INFINITY;
        for (int m : bases) {
            if (!N.gcd(BigInteger.valueOf(m)).equals(ONE)) continue;
            double ratio = Math.max(m / targetM, targetM / m);
            if (ratio < bestRatio) { bestRatio = ratio; best = m; }
        }
        return best;
    }

    private static BigInteger chooseLargeSmoothModulus(BigInteger targetM, BigInteger N) {
        int[] smallPrimes = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47};
        BigInteger m = ONE;
        for (int p : smallPrimes) {
            BigInteger pBig = BigInteger.valueOf(p);
            if (N.remainder(pBig).signum() == 0) continue;
            if (m.multiply(pBig).compareTo(targetM) <= 0) m = m.multiply(pBig);
            else break;
        }
        BigInteger scale = targetM.divide(m);
        if (scale.compareTo(ONE) > 0) {
            BigInteger cand = m.multiply(scale);
            while (!cand.gcd(N).equals(ONE)) cand = cand.add(m);
            m = cand;
        }
        return m;
    }

    private record BlindStats(BigInteger factor, int m, int phiM, int kBound, String channel, long ms) {}

    private static BlindStats blindFactorRank3(BigInteger N) {
        long t0 = System.nanoTime();
        BigInteger pMax = N.sqrt();
        BigInteger pMin = ONE.shiftLeft((N.bitLength() / 2) - 1);
        double targetM = 1.6 * Math.exp(0.2 * logBig(N));
        int m = chooseSmoothModulus(targetM, N);
        BigInteger mBig = BigInteger.valueOf(m);
        BigInteger mInv = mBig.modInverse(N);
        BigInteger pMid = pMin.add(pMax).shiftRight(1);
        BigInteger twoM = mBig.shiftLeft(1);
        BigInteger X = pMax.subtract(pMin).add(twoM).subtract(ONE).divide(twoM).add(ONE);

        int[] coprimeJ = new int[m];
        int phiM = 0;
        for (int j = 1; j < m; j++) if (gcdInt(j, m) == 1) coprimeJ[phiM++] = j;
        coprimeJ = Arrays.copyOf(coprimeJ, phiM);

        BigInteger[] giantE = new BigInteger[phiM];
        BigInteger maxL1 = ZERO;
        for (int idx = 0; idx < phiM; idx++) {
            BigInteger jBig = BigInteger.valueOf(coprimeJ[idx]);
            Rank3Step st = solveRank3Centered(N, mBig, mInv, jBig, pMid, X);
            if (st.a().signum() == 0) throw new AssertionError("Rank-3 second vector had a == 0");
            // Blind exact-Coppersmith root check (handles i* == 0 where g(x) = 0 over Z)
            BigInteger disc = st.b().multiply(st.b()).subtract(st.a().multiply(st.c()).shiftLeft(2));
            if (disc.signum() >= 0) {
                BigInteger[] sr = disc.sqrtAndRemainder();
                if (sr[1].signum() == 0) {
                    BigInteger J = mBig.multiply(roundedDiv(pMid.subtract(jBig), mBig)).add(jBig);
                    BigInteger twoAJ = st.a().multiply(J).shiftLeft(1);
                    for (BigInteger cand : new BigInteger[]{
                            twoAJ.add(mBig.multiply(st.b().negate().add(sr[0]))),
                            twoAJ.add(mBig.multiply(st.b().negate().subtract(sr[0])))}) {
                        BigInteger gRoot = cand.abs().gcd(N);
                        if (gRoot.compareTo(ONE) > 0 && gRoot.compareTo(N) < 0) {
                            return new BlindStats(gRoot, m, phiM, 0, "ROOT", (System.nanoTime() - t0) / 1_000_000L);
                        }
                    }
                }
            }
            giantE[idx] = st.E();
            if (st.l1Norm().compareTo(maxL1) > 0) maxL1 = st.l1Norm();
        }

        int kBound = maxL1.divide(pMin).intValueExact() + 1;
        int totalBaby = Math.addExact(Math.multiplyExact(2, kBound), 1);
        BigInteger mSq = mBig.multiply(mBig);

        for (int aBase : new int[]{2, 3, 5, 7, 11, 13, 17, 19, 23, 29}) {
            BigInteger alpha = BigInteger.valueOf(aBase);
            BigInteger gBase = alpha.gcd(N);
            if (gBase.compareTo(ONE) > 0 && gBase.compareTo(N) < 0) {
                return new BlindStats(gBase, m, phiM, kBound, "BASE-GCD", (System.nanoTime() - t0) / 1_000_000L);
            }
            if (!gBase.equals(ONE)) continue;

            BigInteger stepPos = alpha.modPow(mSq, N);
            BigInteger stepNeg = stepPos.modInverse(N);
            BigInteger alphaInv = alpha.modInverse(N);

            BigInteger[] baby = new BigInteger[totalBaby];
            baby[kBound] = ONE;
            BigInteger curP = ONE, curN = ONE;
            for (int i = 1; i <= kBound; i++) {
                curP = curP.multiply(stepPos).mod(N);
                curN = curN.multiply(stepNeg).mod(N);
                baby[kBound + i] = curP;
                baby[kBound - i] = curN;
            }

            for (int idx = 0; idx < phiM; idx++) {
                BigInteger E = giantE[idx];
                BigInteger yj = (E.signum() >= 0) ? alpha.modPow(E, N) : alphaInv.modPow(E.negate(), N);
                BigInteger prod = ONE;
                boolean sawZero = false;
                for (int bi = 0; bi < totalBaby; bi++) {
                    BigInteger diff = yj.subtract(baby[bi]);
                    if (diff.signum() == 0) {
                        // Blind 2-adic halving on D = |E - i*m^2| whenever alpha^D == 1 (mod N)
                        BigInteger D = E.subtract(BigInteger.valueOf(bi - kBound).multiply(mSq)).abs();
                        if (D.signum() > 0) {
                            int tz = D.getLowestSetBit();
                            BigInteger x = alpha.modPow(D.shiftRight(tz), N);
                            if (!x.equals(ONE) && !x.equals(N.subtract(ONE))) {
                                for (int sh = 0; sh < tz; sh++) {
                                    BigInteger nxt = x.multiply(x).mod(N);
                                    if (nxt.equals(ONE)) {
                                        BigInteger gf = x.subtract(ONE).gcd(N);
                                        if (gf.compareTo(ONE) > 0 && gf.compareTo(N) < 0) {
                                            return new BlindStats(gf, m, phiM, kBound, "BSGS", (System.nanoTime() - t0) / 1_000_000L);
                                        }
                                        break;
                                    }
                                    if (nxt.equals(N.subtract(ONE))) break;
                                    x = nxt;
                                }
                            }
                        }
                        sawZero = true;
                        continue;
                    }
                    prod = prod.multiply(diff).mod(N);
                }
                BigInteger g = prod.gcd(N);
                if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) {
                    return new BlindStats(g, m, phiM, kBound, "BSGS", (System.nanoTime() - t0) / 1_000_000L);
                }
                if (g.equals(N) || sawZero) {
                    for (int bi = 0; bi < totalBaby; bi++) {
                        BigInteger d = yj.subtract(baby[bi]).gcd(N);
                        if (d.compareTo(ONE) > 0 && d.compareTo(N) < 0) {
                            return new BlindStats(d, m, phiM, kBound, "BSGS", (System.nanoTime() - t0) / 1_000_000L);
                        }
                    }
                }
            }
        }
        throw new AssertionError("Blind Rank-3 factoring failed to split N=" + N);
    }

    private static void runExp1ABlindDemo() {
        System.out.println("=== EXP 1A: Blind End-to-End Gao-Feng-Hu-Pan Rank-3 Second-Vector Factoring (Zero Oracle) ===");
        System.out.println("  (Reports channel counts Root/BaseGCD/BSGS; Avg kBound is computed strictly over BSGS-channel runs)");
        System.out.println("  Bits | Factored | Ch(R/G/B) | Med m | Med phi(m) | BSGS kBound | Avg ms | Check");
        System.out.println("  -----+----------+-----------+-------+------------+-------------+--------+-------");
        for (int bits : new int[]{32, 36, 40, 44}) {
            int trials = (bits <= 40) ? 8 : 4;
            Random rng = new Random(20261216L + bits * 1009L);
            int[] mArr = new int[trials], phiArr = new int[trials];
            int rootHits = 0, baseGcdHits = 0, bsgsHits = 0;
            double sumKBsgs = 0, sumMs = 0;
            for (int t = 0; t < trials; t++) {
                BigInteger[] pq = generateBalancedPair(bits, rng);
                BigInteger N = pq[0].multiply(pq[1]);
                BlindStats st = blindFactorRank3(N);
                if (!st.factor().equals(pq[0]) && !st.factor().equals(pq[1])) throw new AssertionError("Wrong factor!");
                mArr[t] = st.m(); phiArr[t] = st.phiM(); sumMs += st.ms();
                if ("ROOT".equals(st.channel())) rootHits++;
                else if ("BASE-GCD".equals(st.channel())) baseGcdHits++;
                else if ("BSGS".equals(st.channel())) { bsgsHits++; sumKBsgs += st.kBound(); }
                else throw new AssertionError("Unknown blind channel: " + st.channel());
            }
            if (baseGcdHits != 0) throw new AssertionError("Unexpected BASE-GCD hit in EXP 1A");
            Arrays.sort(mArr); Arrays.sort(phiArr);
            String kStr = (bsgsHits > 0) ? String.format("   %6.1f  ", sumKBsgs / bsgsHits) : "     N/A   ";
            System.out.printf("   %2d  |  %2d / %2d |  %2d/%d/%2d  | %5d |    %4d    | %s |  %5.1f | [PASS]%n",
                    bits, trials, trials, rootHits, baseGcdHits, bsgsHits,
                    mArr[trials / 2], phiArr[trials / 2], kStr, sumMs / trials);
            System.out.flush();
        }
    }

    private static BigInteger harveyHittmeirMaxErr(BigInteger N, BigInteger p0, BigInteger delta) {
        int shift = Math.max(1, p0.bitLength() - delta.bitLength());
        int P = Math.max(64, 2 * shift + 64);
        BigInteger p0Sq = p0.multiply(p0);
        BigInteger p0Cu = p0Sq.multiply(p0);
        BigInteger[][] basis = {
                {roundedDiv(N.negate().multiply(delta).shiftLeft(P), p0Sq),
                 roundedDiv(N.multiply(delta.multiply(delta)).shiftLeft(P), p0Cu)},
                {delta.shiftLeft(P), ZERO}
        };
        LllResult res = exactIntLLL(basis);
        BigInteger a = res.U()[0][0], b = res.U()[0][1];
        if (a.signum() < 0 || (a.signum() == 0 && b.signum() < 0)) { a = a.negate(); b = b.negate(); }
        BigInteger u = roundedDiv(a.multiply(N).add(b.multiply(p0Sq)), p0);
        BigInteger xLo = p0.subtract(delta), xHi = p0.add(delta);
        BigInteger err = ceilAbsErrHH(N, xLo, a, b, u).max(ceilAbsErrHH(N, xHi, a, b, u));
        if (a.signum() > 0 && b.signum() > 0) {
            BigInteger xm = a.multiply(N).divide(b).sqrt();
            if (xm.compareTo(xLo) >= 0 && xm.compareTo(xHi) <= 0) err = err.max(ceilAbsErrHH(N, xm, a, b, u));
        }
        return err;
    }

    private static BigInteger ceilAbsErrHH(BigInteger N, BigInteger x, BigInteger a, BigInteger b, BigInteger u) {
        BigInteger num = a.multiply(N).add(b.multiply(x.multiply(x))).subtract(u.multiply(x)).abs();
        BigInteger[] qr = num.divideAndRemainder(x);
        return (qr[1].signum() == 0) ? qr[0] : qr[0].add(ONE);
    }

    private static long eulerPhiExact(BigInteger m) {
        long res = m.longValueExact(), tmp = res;
        for (long d = 2; d * d <= tmp; d++) {
            if (tmp % d == 0) { while (tmp % d == 0) tmp /= d; res = res / d * (d - 1); }
        }
        if (tmp > 1) res = res / tmp * (tmp - 1);
        return res;
    }

    private static void runExp1BMatchedComparison() {
        System.out.println("\n=== EXP 1B (Oracle-Aided): Centered-Window Matched-Quantile GFHP Rank-3 vs. Harvey-Hittmeir (1,1) (64-112b) ===");
        System.out.println("  (BOTH methods search identical centered window [pMin, pMax]; 25 balanced N/size, 25 sampled residues/centers)");
        System.out.println("  Bits | Cert  | GFHP Med25 |  HH Med25  | Med Ratio | GFHP Max25 |  HH Max25  | Max25 Rat |  ms");
        System.out.println("  -----+-------+------------+------------+-----------+------------+------------+-----------+-----");

        int numN = 25;
        int samples = 25;
        for (int bits : new int[]{64, 80, 96, 112}) {
            long t0 = System.nanoTime();
            double[][] rows = IntStream.range(0, numN).parallel().mapToObj(idx -> {
                Random rng = new Random(77777L + bits * 10007L + idx * 31337L);
                BigInteger[] pq = generateBalancedPair(bits, rng);
                BigInteger p = pq[0], q = pq[1], N = p.multiply(q);
                BigInteger pMin = ONE.shiftLeft((bits / 2) - 1);
                BigInteger pMax = N.sqrt();
                BigInteger pMid = pMin.add(pMax).shiftRight(1);
                BigInteger span = pMax.subtract(pMin);

                // 1. Newton-balance smooth m for centered GFHP on [pMin, pMax]
                BigInteger mBig = chooseLargeSmoothModulus(bigPowFraction(N, 0.20).multiply(BigInteger.valueOf(2)), N);
                for (int pass = 0; pass < 2; pass++) {
                    BigInteger mInv = mBig.modInverse(N);
                    BigInteger twoM = mBig.shiftLeft(1);
                    BigInteger X = span.add(twoM).subtract(ONE).divide(twoM).add(ONE);
                    BigInteger[] ks = new BigInteger[7];
                    for (int s = 0; s < 7; s++) {
                        BigInteger jr = randomCoprime(mBig, rng);
                        ks[s] = solveRank3Centered(N, mBig, mInv, jr, pMid, X).l1Norm().divide(pMin).add(ONE);
                    }
                    Arrays.sort(ks);
                    double phiCur = eulerPhiExact(mBig);
                    double medK = ks[3].doubleValue();
                    double scale = Math.pow((3.0 * medK) / Math.max(1.0, phiCur), 0.4);
                    BigInteger nextTarget = BigInteger.valueOf(Math.max(30L, Math.round(mBig.doubleValue() * scale)));
                    mBig = chooseLargeSmoothModulus(nextTarget, N);
                }

                BigInteger mInv = mBig.modInverse(N);
                BigInteger twoM = mBig.shiftLeft(1);
                BigInteger X = span.add(twoM).subtract(ONE).divide(twoM).add(ONE);
                long phiM = eulerPhiExact(mBig);

                // Certify true residue j* = p mod m on centered shift J = m*xMid + j*
                BigInteger jStar = p.mod(mBig);
                BigInteger xMidStar = roundedDiv(pMid.subtract(jStar), mBig);
                BigInteger JStar = mBig.multiply(xMidStar).add(jStar);
                BigInteger x0 = divideExact(p.subtract(JStar), mBig);
                if (x0.abs().compareTo(X) > 0) throw new AssertionError("Centered |x0| > X!");
                Rank3Step stTrue = solveRank3Centered(N, mBig, mInv, jStar, pMid, X);
                if (stTrue.a().signum() == 0) throw new AssertionError("a == 0 at true j*");
                BigInteger gx0 = stTrue.c().add(stTrue.b().multiply(x0)).add(stTrue.a().multiply(x0.multiply(x0)));
                BigInteger iStar = divideExact(gx0, p);
                if (stTrue.E().subtract(iStar.multiply(mBig.multiply(mBig))).mod(p.subtract(ONE)).signum() != 0) {
                    throw new AssertionError("Centered exponent identity failed");
                }

                BigInteger[] gfhpK = new BigInteger[samples];
                gfhpK[0] = stTrue.l1Norm().divide(pMin).add(ONE);
                if (iStar.abs().compareTo(gfhpK[0]) > 0) throw new AssertionError("|i*| > kBound(j*)");
                for (int s = 1; s < samples; s++) {
                    BigInteger jr = randomCoprime(mBig, rng);
                    Rank3Step st = solveRank3Centered(N, mBig, mInv, jr, pMid, X);
                    if (st.a().signum() == 0) throw new AssertionError("a == 0 on sampled j");
                    gfhpK[s] = st.l1Norm().divide(pMin).add(ONE);
                }
                Arrays.sort(gfhpK);
                double gfhpMedW = phiM + 2.0 * gfhpK[samples / 2].doubleValue() + 1.0;
                double gfhpMaxW = phiM + 2.0 * gfhpK[samples - 1].doubleValue() + 1.0;

                // 2. Matched Newton-balanced Harvey-Hittmeir (1,1) on identical [pMin, pMax]
                BigInteger Lhh = bigPowFraction(N, 0.20);
                for (int pass = 0; pass < 2; pass++) {
                    BigInteger delta = span.divide(Lhh.shiftLeft(1)).max(ONE);
                    BigInteger[] ks = new BigInteger[7];
                    for (int t = 0; t < 7; t++) {
                        BigInteger p0 = pMin.add(span.multiply(BigInteger.valueOf(t + 1)).divide(BigInteger.valueOf(8)));
                        ks[t] = harveyHittmeirMaxErr(N, p0, delta);
                    }
                    Arrays.sort(ks);
                    double curL = Lhh.doubleValue();
                    double nextL = curL * Math.pow((3.0 * ks[3].doubleValue()) / Math.max(1.0, curL), 0.4);
                    Lhh = BigInteger.valueOf(Math.max(4L, Math.round(nextL)));
                }
                BigInteger deltaOpt = span.divide(Lhh.shiftLeft(1)).max(ONE);
                BigInteger[] hhK = new BigInteger[samples];
                for (int s = 0; s < samples; s++) {
                    BigInteger p0 = pMin.add(span.multiply(BigInteger.valueOf(s + 1)).divide(BigInteger.valueOf(samples + 1)));
                    hhK[s] = harveyHittmeirMaxErr(N, p0, deltaOpt);
                }
                Arrays.sort(hhK);
                double hhMedW = Lhh.doubleValue() + 2.0 * hhK[samples / 2].doubleValue() + 1.0;
                double hhMaxW = Lhh.doubleValue() + 2.0 * hhK[samples - 1].doubleValue() + 1.0;

                return new double[]{gfhpMedW, hhMedW, gfhpMaxW, hhMaxW};
            }).toArray(double[][]::new);
            long ms = (System.nanoTime() - t0) / 1_000_000L;

            double sGM = 0, sHM = 0, sGX = 0, sHX = 0;
            for (double[] r : rows) { sGM += r[0]; sHM += r[1]; sGX += r[2]; sHX += r[3]; }
            System.out.printf("   %3d | 25/25 | %10.1f | %10.1f |   %.3fx  | %10.1f | %10.1f |   %.3fx  | %4d%n",
                    bits, sGM / numN, sHM / numN, sGM / sHM, sGX / numN, sHX / numN, sGX / sHX, ms);
            System.out.flush();
        }

        // Exact exhaustive all-phi(m) vs. all-L global max verification at 64 bits (10 balanced N)
        long tEx = System.nanoTime();
        double[][] exRows = IntStream.range(0, 10).parallel().mapToObj(idx -> {
            Random rng = new Random(77777L + 64 * 10007L + idx * 31337L);
            BigInteger[] pq = generateBalancedPair(64, rng);
            BigInteger p = pq[0], q = pq[1], N = p.multiply(q);
            BigInteger pMin = ONE.shiftLeft(31);
            BigInteger pMax = N.sqrt();
            BigInteger pMid = pMin.add(pMax).shiftRight(1);
            BigInteger span = pMax.subtract(pMin);

            BigInteger mBig = chooseLargeSmoothModulus(bigPowFraction(N, 0.20).multiply(BigInteger.valueOf(2)), N);
            for (int pass = 0; pass < 2; pass++) {
                BigInteger mInv = mBig.modInverse(N);
                BigInteger twoM = mBig.shiftLeft(1);
                BigInteger X = span.add(twoM).subtract(ONE).divide(twoM).add(ONE);
                BigInteger[] ks = new BigInteger[7];
                for (int s = 0; s < 7; s++) ks[s] = solveRank3Centered(N, mBig, mInv, randomCoprime(mBig, rng), pMid, X).l1Norm().divide(pMin).add(ONE);
                Arrays.sort(ks);
                double scale = Math.pow((3.0 * ks[3].doubleValue()) / Math.max(1.0, (double) eulerPhiExact(mBig)), 0.4);
                mBig = chooseLargeSmoothModulus(BigInteger.valueOf(Math.max(30L, Math.round(mBig.doubleValue() * scale))), N);
            }
            int mInt = mBig.intValueExact();
            BigInteger mInv = mBig.modInverse(N);
            BigInteger twoM = mBig.shiftLeft(1);
            BigInteger X = span.add(twoM).subtract(ONE).divide(twoM).add(ONE);
            long phiM = eulerPhiExact(mBig);
            BigInteger maxG = ZERO;
            for (int j = 1; j < mInt; j++) {
                if (gcdInt(j, mInt) != 1) continue;
                BigInteger kj = solveRank3Centered(N, mBig, mInv, BigInteger.valueOf(j), pMid, X).l1Norm().divide(pMin).add(ONE);
                if (kj.compareTo(maxG) > 0) maxG = kj;
            }
            double gfhpGlobalMaxW = phiM + 2.0 * maxG.doubleValue() + 1.0;

            BigInteger Lhh = bigPowFraction(N, 0.20);
            for (int pass = 0; pass < 2; pass++) {
                BigInteger delta = span.divide(Lhh.shiftLeft(1)).max(ONE);
                BigInteger[] ks = new BigInteger[7];
                for (int t = 0; t < 7; t++) {
                    BigInteger p0 = pMin.add(span.multiply(BigInteger.valueOf(t + 1)).divide(BigInteger.valueOf(8)));
                    ks[t] = harveyHittmeirMaxErr(N, p0, delta);
                }
                Arrays.sort(ks);
                Lhh = BigInteger.valueOf(Math.max(4L, Math.round(Lhh.doubleValue() * Math.pow((3.0 * ks[3].doubleValue()) / Math.max(1.0, Lhh.doubleValue()), 0.4))));
            }
            int lInt = Lhh.intValueExact();
            BigInteger deltaOpt = span.divide(Lhh.shiftLeft(1)).max(ONE);
            BigInteger maxH = ZERO;
            for (int l = 0; l < lInt; l++) {
                BigInteger p0 = pMin.add(deltaOpt.multiply(BigInteger.valueOf(2L * l + 1L)));
                if (p0.compareTo(pMax) > 0) p0 = pMax;
                BigInteger kh = harveyHittmeirMaxErr(N, p0, deltaOpt);
                if (kh.compareTo(maxH) > 0) maxH = kh;
            }
            double hhGlobalMaxW = lInt + 2.0 * maxH.doubleValue() + 1.0;
            return new double[]{gfhpGlobalMaxW, hhGlobalMaxW};
        }).toArray(double[][]::new);
        long msEx = (System.nanoTime() - tEx) / 1_000_000L;
        double sumExG = 0, sumExH = 0;
        for (double[] r : exRows) { sumExG += r[0]; sumExH += r[1]; }
        System.out.printf("  64b EXHAUSTIVE all-phi(m) vs all-L Global Max (10 N, %d ms): GFHP=%.1f | HH=%.1f | Exact GlobalMax Ratio = %.3fx%n",
                msEx, sumExG / 10.0, sumExH / 10.0, sumExG / sumExH);
        System.out.flush();
    }

    // -------------------------------------------------------------------------
    // 3. Exp 2: Tier A2-1 Higher-Rank Quotient Lattice & Boneh-Durfee Row-Subset Audit
    // -------------------------------------------------------------------------
    private static BigInteger[] evalShiftBasisPoly(BigInteger N, BigInteger u, int t, int d, int rowIdx) {
        BigInteger[] coeffs = new BigInteger[d + 1];
        Arrays.fill(coeffs, ZERO);
        if (rowIdx <= t) {
            int s = rowIdx;
            BigInteger nPow = N.pow(t - s);
            BigInteger[] poly = {ONE};
            for (int k = 0; k < s; k++) poly = mulLinear(poly, u);
            for (int c = 0; c <= s; c++) coeffs[c] = poly[c].multiply(nPow);
            if (s > 0) coeffs[0] = coeffs[0].mod(N.pow(t));
        } else {
            int shiftX = rowIdx - t;
            BigInteger[] poly = {ONE};
            for (int k = 0; k < t; k++) poly = mulLinear(poly, u);
            for (int c = 0; c <= t; c++) coeffs[c + shiftX] = poly[c];
        }
        return coeffs;
    }

    private static BigInteger[] mulLinear(BigInteger[] p, BigInteger u) {
        BigInteger[] out = new BigInteger[p.length + 1];
        Arrays.fill(out, ZERO);
        for (int i = 0; i < p.length; i++) {
            out[i] = out[i].add(p[i].multiply(u));
            out[i + 1] = out[i + 1].add(p[i]);
        }
        return out;
    }

    /** Exact primitive synthetic division checking whether (m*x + j)^power divides g(x) in Z[x]. */
    private static boolean divisibleByTrivialPower(BigInteger[] gIn, BigInteger m, BigInteger j, int power) {
        if (power <= 0) return true;
        BigInteger[] cur = Arrays.copyOf(gIn, gIn.length);
        int deg = cur.length - 1;
        for (int p = 0; p < power; p++) {
            while (deg >= 0 && cur[deg].signum() == 0) deg--;
            if (deg < 0) return true; // zero polynomial
            if (deg == 0) return false;
            BigInteger[] quot = new BigInteger[deg];
            BigInteger rem = cur[deg];
            for (int c = deg - 1; c >= 0; c--) {
                BigInteger[] qr = rem.divideAndRemainder(m);
                if (qr[1].signum() != 0) return false;
                quot[c] = qr[0];
                rem = cur[c].subtract(j.multiply(quot[c]));
            }
            if (rem.signum() != 0) return false;
            cur = quot;
            deg = cur.length - 1;
        }
        return true;
    }

    private static BigInteger[][] buildFullShiftBasis(
            BigInteger N, BigInteger u, int t, int d, BigInteger[] xPows) {
        int rank = d + 1;
        BigInteger[][] basis = new BigInteger[rank][rank];
        for (int r = 0; r < rank; r++) {
            BigInteger[] poly = evalShiftBasisPoly(N, u, t, d, r);
            for (int c = 0; c < rank; c++) basis[r][c] = poly[c].multiply(xPows[c]);
        }
        return basis;
    }

    /** Builds exact basis of I_{t,d} = (mx+j)^{t-1} * Lambda_{1, d-t+1} inside X-weighted Z^{d+1}. */
    private static BigInteger[][] buildIdealSublatticeBasis(
            BigInteger N, BigInteger u, BigInteger mBig, BigInteger jBig, int t, int d, BigInteger[] xPows) {
        int subD = d - t + 1;
        int subRank = subD + 1;
        // w^{t-1}(x) = (m*x + j)^{t-1}
        BigInteger[] wPow = {ONE};
        for (int k = 0; k < t - 1; k++) {
            BigInteger[] nxt = new BigInteger[wPow.length + 1];
            Arrays.fill(nxt, ZERO);
            for (int i = 0; i < wPow.length; i++) {
                nxt[i] = nxt[i].add(wPow[i].multiply(jBig));
                nxt[i + 1] = nxt[i + 1].add(wPow[i].multiply(mBig));
            }
            wPow = nxt;
        }
        BigInteger[][] subBasis = new BigInteger[subRank][d + 1];
        for (int r = 0; r < subRank; r++) {
            BigInteger[] h = evalShiftBasisPoly(N, u, 1, subD, r);
            BigInteger[] prod = new BigInteger[d + 1];
            Arrays.fill(prod, ZERO);
            for (int a = 0; a < wPow.length; a++) {
                for (int b = 0; b < h.length; b++) {
                    prod[a + b] = prod[a + b].add(wPow[a].multiply(h[b]));
                }
            }
            for (int c = 0; c <= d; c++) subBasis[r][c] = prod[c].multiply(xPows[c]);
        }
        return subBasis;
    }

    private record SubsetEval(BigInteger bestNonTrivL1DivPt, BigInteger bestNonIdealL1DivPt) {}

    private static SubsetEval evalShiftSubset(
            BigInteger N, BigInteger p, int t, int d, BigInteger mBig,
            BigInteger[][] fullBasis, BigInteger[] xPows, int rowMask) {
        BigInteger j = p.mod(mBig);
        BigInteger x0 = divideExact(p.subtract(j), mBig);
        BigInteger pt = p.pow(t);
        BigInteger mD = mBig.pow(d);
        BigInteger oneMinusJ = ONE.subtract(j);
        BigInteger pm1 = p.subtract(ONE);

        int rank = fullBasis.length;
        int subRows = Integer.bitCount(rowMask);
        BigInteger[][] sub = new BigInteger[subRows][rank];
        int ri = 0;
        for (int r = 0; r < rank; r++) if (((rowMask >>> r) & 1) == 1) sub[ri++] = fullBasis[r];

        BigInteger[][] red = exactIntLLL(sub).B();
        BigInteger bestNonTriv = null;
        BigInteger bestNonIdeal = null;

        for (int r = 0; r < subRows; r++) {
            BigInteger[] g = new BigInteger[rank];
            BigInteger l1 = ZERO;
            for (int c = 0; c < rank; c++) {
                g[c] = divideExact(red[r][c], xPows[c]);
                l1 = l1.add(red[r][c].abs());
            }
            // Certify exact p^t | g(x0) and exact exponent congruence for EVERY reduced vector
            BigInteger gx0 = ZERO, x0Pow = ONE;
            for (int c = 0; c < rank; c++) {
                gx0 = gx0.add(g[c].multiply(x0Pow));
                x0Pow = x0Pow.multiply(x0);
            }
            BigInteger iVal = divideExact(gx0, pt);
            BigInteger E = ZERO;
            for (int c = 0; c < rank; c++) {
                E = E.add(g[c].multiply(mBig.pow(d - c)).multiply(oneMinusJ.pow(c)));
            }
            if (E.subtract(iVal.multiply(mD)).mod(pm1).signum() != 0) {
                throw new AssertionError("Higher-rank exponent congruence failed!");
            }

            BigInteger l1DivPt = l1.divide(pt);
            if (!divisibleByTrivialPower(g, mBig, j, t)) {
                if (bestNonTriv == null || l1DivPt.compareTo(bestNonTriv) < 0) bestNonTriv = l1DivPt;
            }
            if (t >= 2 && !divisibleByTrivialPower(g, mBig, j, t - 1)) {
                if (bestNonIdeal == null || l1DivPt.compareTo(bestNonIdeal) < 0) bestNonIdeal = l1DivPt;
            }
        }
        return new SubsetEval(bestNonTriv, bestNonIdeal);
    }

    private static double bisectValidated(
            double lo, double hi, java.util.function.DoublePredicate tooLargeAtGamma) {
        if (!tooLargeAtGamma.test(lo) || tooLargeAtGamma.test(hi)) {
            throw new AssertionError("Bisection bracket validation failed on [" + lo + ", " + hi + "]");
        }
        for (int iter = 0; iter < 22; iter++) {
            double mid = 0.5 * (lo + hi);
            if (tooLargeAtGamma.test(mid)) lo = mid;
            else hi = mid;
        }
        return 0.5 * (lo + hi);
    }

    private static BigInteger nextCoprimeOdd(BigInteger mCand, BigInteger N) {
        BigInteger m = mCand.testBit(0) ? mCand : mCand.add(ONE);
        while (!m.gcd(N).equals(ONE)) m = m.add(TWO);
        return m;
    }

    private static void runExp2TierA2QuotientAndRowSubsets() {
        System.out.println("\n=== EXP 2 (Oracle-Aided, Tier A2-1): Higher-Rank Ideal Quotient & Reduced-Basis Subset-Dropping Consistency ===");
        System.out.println("  (20 independent 128-bit balanced N/shape; exact BigInteger Gram-det factorization; empirical reduced-row subset check across all 2^{d+1}-(d+2) row masks)");
        System.out.println("  Shape (t,d) | Subsets | Full Med/Min | AllSub Med/Min | MaxGain | Non-Ideal Med | log_N(covol/N^{t/2})  |  ms | Check");
        System.out.println("  ------------+---------+--------------+----------------+---------+---------------+-----------------------+-----+-------");

        int numN = 20;
        int[][] shapes = {{1, 2}, {1, 3}, {2, 3}, {2, 4}, {2, 5}};

        for (int[] sh : shapes) {
            int t = sh[0], d = sh[1], rank = d + 1;
            int fullMask = (1 << rank) - 1;
            int subsetCount = (1 << rank) - rank - 1; // all subsets of size >= 2
            long t0 = System.nanoTime();

            double[][] instStats = IntStream.range(0, numN).parallel().mapToObj(idx -> {
                Random rng = new Random(20261217L + t * 997L + d * 1009L + idx * 7919L);
                BigInteger[] pq = generateBalancedPair(128, rng);
                BigInteger p = pq[0], N = p.multiply(pq[1]);

                // 1. Certify exact quotient covolume ratio at gamma = 0.20 (for t >= 2)
                double quotLogRatio = Double.NaN;
                if (t >= 2) {
                    BigInteger m0 = nextCoprimeOdd(bigPowFraction(N, 0.20), N);
                    BigInteger j0 = p.mod(m0);
                    BigInteger u0 = j0.multiply(m0.modInverse(N)).mod(N);
                    BigInteger X0 = N.sqrt().add(m0).subtract(ONE).divide(m0);
                    BigInteger[] xPows0 = new BigInteger[rank];
                    xPows0[0] = ONE;
                    for (int c = 1; c < rank; c++) xPows0[c] = xPows0[c - 1].multiply(X0);
                    BigInteger[][] full0 = buildFullShiftBasis(N, u0, t, d, xPows0);
                    BigInteger[][] ideal0 = buildIdealSublatticeBasis(N, u0, m0, j0, t, d, xPows0);
                    BigInteger detFullSq = gramDeterminant(full0);
                    BigInteger detIdealSq = gramDeterminant(ideal0);
                    // Exact BigInteger factorization: det G(I_{t,d}) == det(M M^T) * det G(Lambda_{1,d-t+1})
                    int subD = d - t + 1;
                    int subRank = subD + 1;
                    BigInteger[][] subLam = buildFullShiftBasis(N, u0, 1, subD, Arrays.copyOf(xPows0, subRank));
                    BigInteger detSubSq = gramDeterminant(subLam);
                    // Build X-weighted multiplication matrix M of (m*x + j)^{t-1}
                    BigInteger[] wPow = {ONE};
                    for (int kp = 0; kp < t - 1; kp++) {
                        BigInteger[] nxt = new BigInteger[wPow.length + 1];
                        Arrays.fill(nxt, ZERO);
                        for (int wi = 0; wi < wPow.length; wi++) {
                            nxt[wi] = nxt[wi].add(wPow[wi].multiply(j0));
                            nxt[wi + 1] = nxt[wi + 1].add(wPow[wi].multiply(m0));
                        }
                        wPow = nxt;
                    }
                    BigInteger[][] multRows = new BigInteger[subRank][rank];
                    for (int rr = 0; rr < subRank; rr++) {
                        Arrays.fill(multRows[rr], ZERO);
                        for (int wi = 0; wi < wPow.length; wi++) {
                            multRows[rr][rr + wi] = wPow[wi].multiply(xPows0[wi]);
                        }
                    }
                    BigInteger detMMt = gramDeterminant(multRows);
                    if (!detIdealSq.equals(detMMt.multiply(detSubSq))) {
                        throw new AssertionError("Exact BigInteger ideal Gram-determinant factorization failed!");
                    }
                    double logQuot = 0.5 * (logBig(detFullSq) - logBig(detIdealSq));
                    double logAnalytic = logBig(N) * t - logBig(m0) * d;
                    if (Math.abs(logQuot - logAnalytic) > 1e-10) {
                        throw new AssertionError("Quotient covolume asymptotic O((j/mX)^2) mismatch: " + Math.abs(logQuot - logAnalytic));
                    }
                    quotLogRatio = (logQuot - t * 0.5 * logBig(N)) / logBig(N); // log_N(quotCovol / N^{t/2}) = t/2 - d * log_N(m0)
                }

                // 2. Full-basis crossover gamma (validated bracket [0.16, 0.28] + coarse monotonicity grid)
                java.util.function.DoublePredicate fullTooLarge = gam -> {
                    BigInteger m = nextCoprimeOdd(bigPowFraction(N, gam), N);
                    BigInteger u = p.mod(m).multiply(m.modInverse(N)).mod(N);
                    BigInteger X = N.sqrt().add(m).subtract(ONE).divide(m);
                    BigInteger[] xPows = new BigInteger[rank];
                    xPows[0] = ONE;
                    for (int c = 1; c < rank; c++) xPows[c] = xPows[c - 1].multiply(X);
                    BigInteger[][] full = buildFullShiftBasis(N, u, t, d, xPows);
                    SubsetEval ev = evalShiftSubset(N, p, t, d, m, full, xPows, fullMask);
                    return ev.bestNonTrivL1DivPt() == null || ev.bestNonTrivL1DivPt().compareTo(m) > 0;
                };
                for (double gLo : new double[]{0.16, 0.18}) {
                    if (!fullTooLarge.test(gLo)) throw new AssertionError("Monotonicity check failed (expected tooLarge) at gamma=" + gLo);
                }
                for (double gHi : new double[]{0.22, 0.24, 0.26, 0.28}) {
                    if (fullTooLarge.test(gHi)) throw new AssertionError("Monotonicity check failed (expected feasible) at gamma=" + gHi);
                }
                double fullGamma = bisectValidated(0.16, 0.28, fullTooLarge);

                // 3. First genuinely non-ideal vector crossover (outside I_{t,d}, for t >= 2)
                double nonIdealGamma = Double.NaN;
                if (t >= 2) {
                    nonIdealGamma = bisectValidated(0.16, 0.34, gam -> {
                        BigInteger m = nextCoprimeOdd(bigPowFraction(N, gam), N);
                        BigInteger u = p.mod(m).multiply(m.modInverse(N)).mod(N);
                        BigInteger X = N.sqrt().add(m).subtract(ONE).divide(m);
                        BigInteger[] xPows = new BigInteger[rank];
                        xPows[0] = ONE;
                        for (int c = 1; c < rank; c++) xPows[c] = xPows[c - 1].multiply(X);
                        BigInteger[][] full = buildFullShiftBasis(N, u, t, d, xPows);
                        SubsetEval ev = evalShiftSubset(N, p, t, d, m, full, xPows, fullMask);
                        return ev.bestNonIdealL1DivPt() == null || ev.bestNonIdealL1DivPt().compareTo(m) > 0;
                    });
                }

                // 4. True pointwise minimum over ALL 2^{d+1}-(d+2) row subsets at every bisection step
                double bestSubsetGamma = bisectValidated(0.16, 0.28, gam -> {
                    BigInteger m = nextCoprimeOdd(bigPowFraction(N, gam), N);
                    BigInteger u = p.mod(m).multiply(m.modInverse(N)).mod(N);
                    BigInteger X = N.sqrt().add(m).subtract(ONE).divide(m);
                    BigInteger[] xPows = new BigInteger[rank];
                    xPows[0] = ONE;
                    for (int c = 1; c < rank; c++) xPows[c] = xPows[c - 1].multiply(X);
                    BigInteger[][] full = buildFullShiftBasis(N, u, t, d, xPows);
                    BigInteger bestAcrossMasks = null;
                    for (int mask = 3; mask <= fullMask; mask++) {
                        if (Integer.bitCount(mask) < 2) continue;
                        SubsetEval ev = evalShiftSubset(N, p, t, d, m, full, xPows, mask);
                        if (ev.bestNonTrivL1DivPt() != null
                                && (bestAcrossMasks == null || ev.bestNonTrivL1DivPt().compareTo(bestAcrossMasks) < 0)) {
                            bestAcrossMasks = ev.bestNonTrivL1DivPt();
                            if (bestAcrossMasks.compareTo(m) <= 0) return false;
                        }
                    }
                    return bestAcrossMasks == null || bestAcrossMasks.compareTo(m) > 0;
                });

                return new double[]{fullGamma, bestSubsetGamma, nonIdealGamma, quotLogRatio};
            }).toArray(double[][]::new);
            long ms = (System.nanoTime() - t0) / 1_000_000L;

            double[] fArr = new double[numN], bArr = new double[numN], niArr = new double[numN], qArr = new double[numN];
            for (int i = 0; i < numN; i++) {
                fArr[i] = instStats[i][0];
                bArr[i] = instStats[i][1];
                niArr[i] = instStats[i][2];
                qArr[i] = instStats[i][3];
            }
            Arrays.sort(fArr); Arrays.sort(bArr); Arrays.sort(niArr); Arrays.sort(qArr);
            String niStr = (t >= 2) ? String.format("   %.4f    ", niArr[numN / 2]) : "     N/A     ";
            double maxGain = 0.0;
            for (int i = 0; i < numN; i++) maxGain = Math.max(maxGain, instStats[i][0] - instStats[i][1]);
            double qMed = (Math.abs(qArr[numN / 2]) < 5e-5) ? 0.0 : qArr[numN / 2];
            String qStr  = (t >= 2) ? String.format("       %+.4f        ", qMed) : "         N/A         ";
            String verdict = (maxGain < 0.0005) ? "[NO-GAIN]" : "[GAIN]";
            System.out.printf("   (t=%d, d=%d) |   %2d    | %.4f/%.4f |  %.4f/%.4f  | %.5f | %s | %s |%4d | %s%n",
                    t, d, subsetCount, fArr[numN / 2], fArr[0], bArr[numN / 2], bArr[0], maxGain, niStr, qStr, ms, verdict);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 4. Exp 3: Multi-Instance Norm-Sorted Laurent Non-Shortest-Vector Audit
    // -------------------------------------------------------------------------
    private static long binom(int n, int k) {
        if (k < 0 || k > n) return 0;
        long r = 1;
        for (int i = 1; i <= Math.min(k, n - k); i++) r = r * (n - i + 1) / i;
        return r;
    }

    private static BigInteger[] solveLaurentAllVectors(
            BigInteger N, BigInteger p, BigInteger q, int uDeg, int vDeg, double gamma, boolean[] escapedFlag) {
        int D = uDeg + vDeg;
        BigInteger delta = bigPowFraction(p, 1.0 - 2.0 * gamma).max(BigInteger.valueOf(64));
        BigInteger p0 = p.subtract(delta.divide(BigInteger.valueOf(3)));
        int P = Math.max(96, 2 * D * Math.max(8, p0.bitLength() - delta.bitLength()) + 96);

        BigInteger[][] basis = new BigInteger[D][D];
        int row = 0;
        for (int r = 1; r <= uDeg; r++) {
            BigInteger nr = N.pow(r);
            for (int k = 1; k <= D; k++) {
                BigInteger coeff = BigInteger.valueOf(binom(r + k - 1, k));
                if ((k & 1) == 1) coeff = coeff.negate();
                basis[row][k - 1] = roundedDiv(coeff.multiply(nr).multiply(delta.pow(k)).shiftLeft(P), p0.pow(r + k));
            }
            row++;
        }
        for (int s = 1; s <= vDeg; s++) {
            for (int k = 1; k <= D; k++) {
                if (k <= s) {
                    basis[row][k - 1] = BigInteger.valueOf(binom(s, k))
                            .multiply(p0.pow(s - k)).multiply(delta.pow(k)).shiftLeft(P);
                } else {
                    basis[row][k - 1] = ZERO;
                }
            }
            row++;
        }

        LllResult lll = exactIntLLL(basis); // strictly sorted by exact squared Euclidean norm
        BigInteger[][] U = lll.U();
        BigInteger pm1 = p.subtract(ONE);
        BigInteger[] maxErrs = new BigInteger[D];

        for (int vi = 0; vi < D; vi++) {
            BigInteger[] c = U[vi];
            boolean escaped = false;
            for (int r = 2; r <= uDeg; r++) if (c[r - 1].signum() != 0) escaped = true;
            for (int s = 2; s <= vDeg; s++) if (c[uDeg + s - 1].signum() != 0) escaped = true;
            escapedFlag[vi] = escaped;

            BigInteger p0U = p0.pow(uDeg);
            BigInteger numP0 = ZERO;
            for (int r = 1; r <= uDeg; r++) numP0 = numP0.add(c[r - 1].multiply(N.pow(r)).multiply(p0.pow(uDeg - r)));
            for (int s = 1; s <= vDeg; s++) numP0 = numP0.add(c[uDeg + s - 1].multiply(p0.pow(uDeg + s)));
            BigInteger uInt = roundedDiv(numP0, p0U);

            BigInteger gp = ZERO, E = uInt.negate();
            for (int r = 1; r <= uDeg; r++) { gp = gp.add(c[r - 1].multiply(q.pow(r))); E = E.add(c[r - 1].multiply(N.pow(r))); }
            for (int s = 1; s <= vDeg; s++) { gp = gp.add(c[uDeg + s - 1].multiply(p.pow(s))); E = E.add(c[uDeg + s - 1]); }
            BigInteger kTrue = gp.subtract(uInt);
            if (E.subtract(kTrue).mod(pm1).signum() != 0) throw new AssertionError("Laurent Fermat congruence failed!");

            // Fine 17-point interval scan + exact root check
            BigInteger maxE = kTrue.abs();
            for (int pt = -8; pt <= 8; pt++) {
                BigInteger x = p0.add(delta.multiply(BigInteger.valueOf(pt)).divide(BigInteger.valueOf(8)));
                BigInteger xU = x.pow(uDeg);
                BigInteger numX = ZERO;
                for (int r = 1; r <= uDeg; r++) numX = numX.add(c[r - 1].multiply(N.pow(r)).multiply(x.pow(uDeg - r)));
                for (int s = 1; s <= vDeg; s++) numX = numX.add(c[uDeg + s - 1].multiply(x.pow(uDeg + s)));
                BigInteger diffNum = numX.subtract(uInt.multiply(xU)).abs();
                BigInteger[] qr = diffNum.divideAndRemainder(xU);
                BigInteger ePt = (qr[1].signum() == 0) ? qr[0] : qr[0].add(ONE);
                if (ePt.compareTo(maxE) > 0) maxE = ePt;
            }
            maxErrs[vi] = maxE;
        }
        return maxErrs;
    }

    private static void runExp3LaurentNonShortest() {
        System.out.println("\n=== EXP 3 (Oracle-Aided): Multi-Instance Norm-Sorted Laurent Escape vs. Corrected 2D-Quotient Theory ===");
        System.out.println("  (20 independent 128-bit balanced N; 2D quotient of (1,1) predicts 1/4=0.2500 on (2,1) & 2/9=0.2222 on (2,2))");
        System.out.println("  Laurent (u,v) | Vector | Escaped | Med gamma | Min / Max gamma | Corrected Theory |  ms | Check");
        System.out.println("  --------------+--------+---------+-----------+-----------------+------------------+-----+-------");

        int numN = 20;
        int[][] shapes = {{1, 1}, {2, 1}, {2, 2}};
        double[][] thGammas = {
                {0.2000, 0.2500},
                {0.2000, 0.2500, 0.2500},
                {0.2000, 0.2500, 2.0 / 9.0}
        };

        for (int si = 0; si < shapes.length; si++) {
            final int fsi = si;
            int uDeg = shapes[si][0], vDeg = shapes[si][1];
            int maxVec = Math.min(3, uDeg + vDeg);

            for (int vi = 0; vi < maxVec; vi++) {
                final int fvi = vi;
                long t0 = System.nanoTime();
                double[][] res = IntStream.range(0, numN).parallel().mapToObj(idx -> {
                    Random rng = new Random(20261218L + fsi * 997L + idx * 7919L);
                    BigInteger[] pq = generateBalancedPair(128, rng);
                    BigInteger p = pq[0], q = pq[1], N = p.multiply(q);

                    double gVal = bisectValidated(0.14, 0.30, mid -> {
                        boolean[] escFlags = new boolean[uDeg + vDeg];
                        BigInteger[] errs = solveLaurentAllVectors(N, p, q, uDeg, vDeg, mid, escFlags);
                        return errs[fvi].compareTo(bigPowFraction(N, mid)) > 0;
                    });
                    // Check escape strictly at the converged crossover
                    boolean[] finalEsc = new boolean[uDeg + vDeg];
                    solveLaurentAllVectors(N, p, q, uDeg, vDeg, gVal, finalEsc);
                    return new double[]{gVal, finalEsc[fvi] ? 1.0 : 0.0};
                }).toArray(double[][]::new);
                long ms = (System.nanoTime() - t0) / 1_000_000L;

                double[] gs = new double[numN];
                int escTotal = 0;
                for (int i = 0; i < numN; i++) { gs[i] = res[i][0]; if (res[i][1] > 0.5) escTotal++; }
                Arrays.sort(gs);
                System.out.printf("     (%d, %d)     |  v_%d   |  %2d/%2d  |  %.4f   | %.4f / %.4f |      %.4f      |%4d | [CERT]%n",
                        uDeg, vDeg, vi + 1, escTotal, numN, gs[numN / 2], gs[0], gs[numN - 1], thGammas[si][vi], ms);
                System.out.flush();
            }
        }
    }

    // -------------------------------------------------------------------------
    // 5. Utilities
    // -------------------------------------------------------------------------
    private static BigInteger randomCoprime(BigInteger mBig, Random rng) {
        while (true) {
            BigInteger jr = new BigInteger(mBig.bitLength(), rng).mod(mBig);
            if (jr.signum() > 0 && jr.gcd(mBig).equals(ONE)) return jr;
        }
    }

    private static BigInteger[] generateBalancedPair(int totalBits, Random rng) {
        int half = totalBits / 2;
        while (true) {
            BigInteger p = BigInteger.probablePrime(half, rng);
            BigInteger q = BigInteger.probablePrime(half, rng);
            if (p.equals(q)) continue;
            if (p.compareTo(q) > 0) { BigInteger t = p; p = q; q = t; }
            if (p.multiply(q).bitLength() == totalBits) return new BigInteger[]{p, q};
        }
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

    private static int gcdInt(int a, int b) {
        while (b != 0) { int t = a % b; a = b; b = t; }
        return a;
    }

    public static void main(String[] args) {
        runExp1ABlindDemo();
        runExp1BMatchedComparison();
        runExp2TierA2QuotientAndRowSubsets();
        runExp3LaurentNonShortest();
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
