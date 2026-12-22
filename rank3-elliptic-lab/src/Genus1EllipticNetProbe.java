import java.math.BigInteger;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Map;
import java.util.Random;
import java.util.stream.IntStream;

/**
 * Genus1EllipticNetProbe (JDK 21+, tested on JDK 27)
 *
 * Patched Step 2A audit of genus-1 elliptic-curve and elliptic-net factoring boundaries:
 *   - Self-tests: Exact affine E(F_p) law vs. Stange Rank-1 O(log n) EDS AND matched
 *                 Montgomery x-only ladder on isomorphic curves over F_101; Rank-2 net
 *                 W(m,n) across zeros; exact Legendre-sum #E(F_1009) vs. BSGS counter.
 *   - Probe 1:    Exact Stanica-Mulder-Hittmeir (arXiv:2606.13018 / 2611.06580) genus-1
 *                 overlap identity & sharp shifted Hasse-Weil bound |K(A,B)+1| <= 2*sqrt(ell)
 *                 across 10 moduli x 364 primes (7 <= ell <= 2500), plus N^{-o(1)} scaling.
 *   - Probe 2A:   Stange Rank-1 net ladder (1 initial inversion + inversion-free inner loop)
 *                 vs. Montgomery x-only ladder on the EXACT same isomorphic curve & point.
 *   - Probe 2B:   Single-curve blind Rank-2 elliptic net W(m,n) mod N splitting radius B*
 *                 with fixed Bmax cap (no pq-gated retry loop), reporting exact split rate.
 *   - Probe 3A:   Rank-1 EDS subgroup-residue MI upper-bound audit with plug-in null bias.
 *   - Probe 3B:   Generic Hasse-Weil |a_p|/2^{(b-0.5)/4} vs. Sato-Tate 8/(3*pi)=0.8488 and CM collapse.
 */
public final class Genus1EllipticNetProbe {

    private static final BigInteger ZERO  = BigInteger.ZERO;
    private static final BigInteger ONE   = BigInteger.ONE;
    private static final BigInteger TWO   = BigInteger.TWO;
    private static final BigInteger THREE = BigInteger.valueOf(3);
    private static final BigInteger FOUR  = BigInteger.valueOf(4);
    private static final int[] PRIMES     = sievePrimes(10_000);

    // -------------------------------------------------------------------------
    // 1. Exact Affine Short-Weierstrass Arithmetic Over F_p (Ground-Truth Oracle)
    // -------------------------------------------------------------------------
    private record Point(BigInteger x, BigInteger y, boolean inf) {
        static final Point O = new Point(ZERO, ZERO, true);
    }

    private record MatchedCurve(
            BigInteger xM, BigInteger a24,
            BigInteger xW, BigInteger yW, BigInteger aW, BigInteger bW
    ) {}

    /**
     * Constructs a Montgomery curve y^2 = x^3 + A_M x^2 + x through (x0, y0) mod M
     * and its exact short-Weierstrass isomorphic image Y^2 = X^3 + A_W X + B_W via X = x + A_M/3.
     */
    private static MatchedCurve buildMatchedMontgomeryWeierstrass(BigInteger M, Random rng) {
        BigInteger inv3 = THREE.modInverse(M);
        BigInteger inv4 = FOUR.modInverse(M);
        BigInteger inv27 = BigInteger.valueOf(27).modInverse(M);

        for (int tries = 0; tries < 256; tries++) {
            BigInteger x0 = BigInteger.valueOf(3 + rng.nextInt(500));
            BigInteger y0 = BigInteger.valueOf(5 + rng.nextInt(500));
            if (!x0.gcd(M).equals(ONE) || !y0.shiftLeft(1).gcd(M).equals(ONE)) continue;

            BigInteger x0Sq = x0.multiply(x0).mod(M);
            BigInteger aM = y0.multiply(y0).subtract(x0Sq.multiply(x0)).subtract(x0)
                    .mod(M).multiply(x0Sq.modInverse(M)).mod(M);
            BigInteger discM = aM.multiply(aM).subtract(FOUR).mod(M);
            if (!discM.gcd(M).equals(ONE)) continue;

            BigInteger a24 = aM.add(TWO).multiply(inv4).mod(M);
            BigInteger xW = x0.add(aM.multiply(inv3)).mod(M);
            BigInteger aMSq = aM.multiply(aM).mod(M);
            BigInteger aW = ONE.subtract(aMSq.multiply(inv3)).mod(M);
            BigInteger bW = TWO.multiply(aMSq).multiply(aM).multiply(inv27)
                    .subtract(aM.multiply(inv3)).mod(M);

            // Certify point lies on Weierstrass curve mod M
            BigInteger lhs = y0.multiply(y0).mod(M);
            BigInteger rhs = xW.pow(3).add(aW.multiply(xW)).add(bW).mod(M);
            if (!lhs.equals(rhs)) throw new AssertionError("Montgomery-to-Weierstrass isomorphism mismatch!");
            if (!aW.multiply(aW).multiply(aW).multiply(FOUR)
                    .add(BigInteger.valueOf(27).multiply(bW).multiply(bW)).gcd(M).equals(ONE)) {
                continue;
            }
            return new MatchedCurve(x0, a24, xW, y0, aW, bW);
        }
        throw new IllegalStateException("Failed to build matched Montgomery/Weierstrass curve");
    }

    private static Point ecAddFp(Point P, Point Q, BigInteger A, BigInteger p) {
        if (P.inf()) return Q;
        if (Q.inf()) return P;
        if (P.x().equals(Q.x())) {
            if (P.y().add(Q.y()).mod(p).signum() == 0) return Point.O;
            BigInteger num = THREE.multiply(P.x()).multiply(P.x()).add(A).mod(p);
            BigInteger den = P.y().shiftLeft(1).mod(p);
            BigInteger lam = num.multiply(den.modInverse(p)).mod(p);
            BigInteger x3 = lam.multiply(lam).subtract(P.x().shiftLeft(1)).mod(p);
            BigInteger y3 = lam.multiply(P.x().subtract(x3)).subtract(P.y()).mod(p);
            return new Point(x3, y3, false);
        }
        BigInteger num = Q.y().subtract(P.y()).mod(p);
        BigInteger den = Q.x().subtract(P.x()).mod(p);
        BigInteger lam = num.multiply(den.modInverse(p)).mod(p);
        BigInteger x3 = lam.multiply(lam).subtract(P.x()).subtract(Q.x()).mod(p);
        BigInteger y3 = lam.multiply(P.x().subtract(x3)).subtract(P.y()).mod(p);
        return new Point(x3, y3, false);
    }

    private static Point ecNegFp(Point P, BigInteger p) {
        return P.inf() ? P : new Point(P.x(), p.subtract(P.y()).mod(p), false);
    }

    private static Point ecMulFp(Point P, long k, BigInteger A, BigInteger p) {
        if (k == 0L || P.inf()) return Point.O;
        Point cur = (k < 0L) ? ecNegFp(P, p) : P;
        long e = Math.abs(k);
        Point acc = Point.O;
        while (e > 0L) {
            if ((e & 1L) == 1L) acc = ecAddFp(acc, cur, A, p);
            e >>>= 1;
            if (e > 0L) cur = ecAddFp(cur, cur, A, p);
        }
        return acc;
    }

    /** Exact #E(F_p) via Hasse-interval BSGS on E and its quadratic twist (p <= 2^26). */
    private static long countPointsBSGS(BigInteger A, BigInteger B, long pLong) {
        BigInteger p = BigInteger.valueOf(pLong);
        long pPlus1 = pLong + 1L;
        long maxAp = (long) Math.floor(2.0 * Math.sqrt((double) pLong));
        int stepB = (int) Math.ceil(Math.sqrt(2.0 * maxAp + 1.0));
        Random rng = new Random(pLong * 31337L ^ A.longValue());

        long low = pPlus1 - maxAp;
        long high = pPlus1 + maxAp;

        long dNqr = 2L;
        while (legendreInt(dNqr, (int) pLong) != -1) dNqr++;
        BigInteger dBig = BigInteger.valueOf(dNqr);
        BigInteger At = A.multiply(dBig).multiply(dBig).mod(p);
        BigInteger Bt = B.multiply(dBig).multiply(dBig).multiply(dBig).mod(p);

        long[] cand = new long[0];
        boolean initialized = false;

        for (int attempt = 0; attempt < 24; attempt++) {
            boolean useTwist = (attempt & 1) == 1;
            BigInteger cA = useTwist ? At : A;
            BigInteger cB = useTwist ? Bt : B;
            Point P = samplePointFp(cA, cB, p, rng);
            if (P == null) continue;

            Map<Point, Integer> baby = new HashMap<>(2 * stepB + 8);
            Point cur = Point.O;
            for (int j = 0; j < stepB; j++) {
                baby.putIfAbsent(cur, j);
                cur = ecAddFp(cur, P, cA, p);
            }
            Point giantPos = cur;
            Point giantNeg = ecNegFp(giantPos, p);

            Point basePos = ecMulFp(P, pPlus1, cA, p);
            Point baseNeg = basePos;
            long foundOrder = -1L;
            int maxK = (int) ((maxAp / stepB) + 2);
            for (int k = 0; k <= maxK; k++) {
                Integer jp = baby.get(basePos);
                if (jp != null) {
                    long m = pPlus1 + (long) k * stepB - jp;
                    if (m >= low && m <= high && ecMulFp(P, m, cA, p).inf()) { foundOrder = m; break; }
                }
                if (k > 0) {
                    Integer jn = baby.get(baseNeg);
                    if (jn != null) {
                        long m = pPlus1 - (long) k * stepB - jn;
                        if (m >= low && m <= high && ecMulFp(P, m, cA, p).inf()) { foundOrder = m; break; }
                    }
                }
                basePos = ecAddFp(basePos, giantPos, cA, p);
                baseNeg = ecAddFp(baseNeg, giantNeg, cA, p);
            }
            if (foundOrder == -1L) continue;

            long ordP = exactPointOrderFp(P, foundOrder, cA, p);
            if (!initialized) {
                long first = ((low + ordP - 1L) / ordP) * ordP;
                int cnt = (int) ((high - first) / ordP) + 1;
                if (cnt > 100_000) continue;
                long[] nextCand = new long[cnt];
                int idx = 0;
                for (long m = first; m <= high; m += ordP) {
                    nextCand[idx++] = useTwist ? (2L * pPlus1 - m) : m;
                }
                Arrays.sort(nextCand);
                cand = nextCand;
                initialized = true;
            } else {
                long[] filtered = new long[cand.length];
                int idx = 0;
                for (long h : cand) {
                    long target = useTwist ? (2L * pPlus1 - h) : h;
                    if (target % ordP == 0L) filtered[idx++] = h;
                }
                cand = Arrays.copyOf(filtered, idx);
            }
            if (cand.length == 1) return cand[0];
        }
        throw new IllegalStateException("BSGS point count did not narrow uniquely for p=" + pLong);
    }

    private static long exactPointOrderFp(Point P, long mult, BigInteger A, BigInteger p) {
        long ord = mult, rem = mult;
        for (long d = 2L; d * d <= rem; d++) {
            if (rem % d == 0L) {
                while (rem % d == 0L) rem /= d;
                while (ord % d == 0L && ecMulFp(P, ord / d, A, p).inf()) ord /= d;
            }
        }
        if (rem > 1L && ord % rem == 0L && ecMulFp(P, ord / rem, A, p).inf()) ord /= rem;
        return ord;
    }

    private static Point samplePointFp(BigInteger A, BigInteger B, BigInteger p, Random rng) {
        int pInt = p.intValueExact();
        for (int tries = 0; tries < 64; tries++) {
            long rawX = rng.nextLong(); long xL = (rawX == Long.MIN_VALUE) ? Long.remainderUnsigned(rawX, pInt) : (Math.abs(rawX) % pInt);
            BigInteger x = BigInteger.valueOf(xL);
            BigInteger rhs = x.pow(3).add(A.multiply(x)).add(B).mod(p);
            int rInt = rhs.intValueExact();
            if (rInt == 0) return new Point(x, ZERO, false);
            if (legendreInt(rInt, pInt) == 1) {
                int yInt = sqrtModPrimeInt(rInt, pInt);
                return new Point(x, BigInteger.valueOf(yInt), false);
            }
        }
        return null;
    }

    // -------------------------------------------------------------------------
    // 2. Stange Rank-1 O(log n) Elliptic-Net Ladder & Exact Montgomery Ladder
    // -------------------------------------------------------------------------
    private static BigInteger[] initEdsSeed(BigInteger x1, BigInteger y1, BigInteger A, BigInteger B, BigInteger M) {
        BigInteger x2 = x1.multiply(x1).mod(M);
        BigInteger x3 = x2.multiply(x1).mod(M);
        BigInteger x4 = x2.multiply(x2).mod(M);
        BigInteger x6 = x4.multiply(x2).mod(M);
        BigInteger a2 = A.multiply(A).mod(M);
        BigInteger a3 = a2.multiply(A).mod(M);
        BigInteger b2 = B.multiply(B).mod(M);

        BigInteger w0 = ZERO;
        BigInteger w1 = ONE;
        BigInteger w2 = y1.shiftLeft(1).mod(M);
        BigInteger w3 = THREE.multiply(x4)
                .add(BigInteger.valueOf(6).multiply(A).multiply(x2))
                .add(BigInteger.valueOf(12).multiply(B).multiply(x1))
                .subtract(a2).mod(M);

        BigInteger poly4 = x6
                .add(BigInteger.valueOf(5).multiply(A).multiply(x4))
                .add(BigInteger.valueOf(20).multiply(B).multiply(x3))
                .subtract(BigInteger.valueOf(5).multiply(a2).multiply(x2))
                .subtract(FOUR.multiply(A).multiply(B).multiply(x1))
                .subtract(BigInteger.valueOf(8).multiply(b2))
                .subtract(a3).mod(M);
        BigInteger w4 = FOUR.multiply(y1).multiply(poly4).mod(M);

        BigInteger w2Cu = w2.multiply(w2).mod(M).multiply(w2).mod(M);
        BigInteger w3Cu = w3.multiply(w3).mod(M).multiply(w3).mod(M);
        BigInteger w5 = w4.multiply(w2Cu).subtract(w3Cu).mod(M);
        return new BigInteger[]{w0, w1, w2, w3, w4, w5};
    }

    /**
     * Exact Stange O(log n) rank-1 elliptic-net ladder (1 initial modular inversion of W(2),
     * followed by an inversion-free inner double-and-add loop at 40 mults/bit).
     */
    private static BigInteger stangeRank1Net(
            BigInteger x1, BigInteger y1, BigInteger A, BigInteger B, BigInteger M,
            BigInteger n, long[] multCounter) {
        if (n.signum() == 0) return ZERO;
        if (n.equals(ONE)) return ONE;
        BigInteger[] w = initEdsSeed(x1, y1, A, B, M);
        if (n.bitLength() <= 3 && n.intValue() <= 5) return w[n.intValue()];

        BigInteger w2Inv = w[2].modInverse(M);
        BigInteger[] V = {
                M.subtract(w[2]).mod(M), M.subtract(ONE).mod(M), ZERO, ONE,
                w[2], w[3], w[4], w[5]
        };
        BigInteger[] S = new BigInteger[8];
        BigInteger[] C = new BigInteger[8];
        BigInteger[] nextV = new BigInteger[8];
        long mults = 0L;

        for (int bit = n.bitLength() - 2; bit >= 0; bit--) {
            boolean addOne = n.testBit(bit);
            for (int i = 0; i < 8; i++) { S[i] = V[i].multiply(V[i]).mod(M); mults++; }
            for (int i = 0; i < 8; i++) { C[i] = S[i].multiply(V[i]).mod(M); mults++; }

            int startOff = addOne ? -2 : -3;
            for (int t = 0; t < 8; t++) {
                int target = startOff + t;
                if ((target & 1) == 0) {
                    int i = target >> 1;
                    BigInteger p1 = V[5 + i].multiply(S[2 + i]).mod(M);
                    BigInteger p2 = V[1 + i].multiply(S[4 + i]).mod(M);
                    BigInteger diff = p1.subtract(p2);
                    if (diff.signum() < 0) diff = diff.add(M);
                    nextV[t] = V[3 + i].multiply(diff).mod(M).multiply(w2Inv).mod(M);
                    mults += 4;
                } else {
                    int i = (target - 1) >> 1;
                    BigInteger p1 = V[5 + i].multiply(C[3 + i]).mod(M);
                    BigInteger p2 = V[2 + i].multiply(C[4 + i]).mod(M);
                    BigInteger diff = p1.subtract(p2);
                    if (diff.signum() < 0) diff = diff.add(M);
                    nextV[t] = diff;
                    mults += 2;
                }
            }
            BigInteger[] tmp = V; V = nextV; nextV = tmp;
        }
        multCounter[0] += mults;
        return V[3];
    }

    /** Exact projective Montgomery x-only ladder for y^2 = x^3 + A_M x^2 + x with a24 = (A_M+2)/4. */
    private static BigInteger montgomeryLadderZ(
            BigInteger xP, BigInteger a24, BigInteger M, BigInteger n, long[] multCounter) {
        BigInteger x1 = xP;
        BigInteger x2 = ONE, z2 = ZERO;
        BigInteger x3 = xP, z3 = ONE;
        long mults = 0L;

        for (int bit = n.bitLength() - 1; bit >= 0; bit--) {
            boolean b = n.testBit(bit);
            if (b) {
                BigInteger tx = x2; x2 = x3; x3 = tx;
                BigInteger tz = z2; z2 = z3; z3 = tz;
            }
            BigInteger A = x2.add(z2).mod(M);
            BigInteger AA = A.multiply(A).mod(M);
            BigInteger B = x2.subtract(z2).mod(M);
            BigInteger BB = B.multiply(B).mod(M);
            BigInteger E = AA.subtract(BB).mod(M);
            BigInteger C = x3.add(z3).mod(M);
            BigInteger D = x3.subtract(z3).mod(M);
            BigInteger DA = D.multiply(A).mod(M);
            BigInteger CB = C.multiply(B).mod(M);
            BigInteger s1 = DA.add(CB).mod(M);
            BigInteger s2 = DA.subtract(CB).mod(M);
            x3 = s1.multiply(s1).mod(M);
            z3 = x1.multiply(s2.multiply(s2).mod(M)).mod(M);
            x2 = AA.multiply(BB).mod(M);
            // Exact Montgomery doubling denominator: 4*x*z*(x^2 + A_M*x*z + z^2) = E*(BB + a24*E)
            z2 = E.multiply(BB.add(a24.multiply(E)).mod(M)).mod(M);
            mults += 11;

            if (b) {
                BigInteger tx = x2; x2 = x3; x3 = tx;
                BigInteger tz = z2; z2 = z3; z3 = tz;
            }
        }
        multCounter[0] += mults;
        return z2;
    }

    // -------------------------------------------------------------------------
    // 3. Stange Rank-2 Elliptic Net W(m, n) Table Builder (Blind Over Z/MZ)
    // -------------------------------------------------------------------------
    private record Rank2NetResult(BigInteger[][] upperGrid, int bestSplitR, BigInteger factor) {}

    private static Rank2NetResult buildRank2Net(
            BigInteger x1, BigInteger y1, BigInteger x2, BigInteger y2,
            BigInteger A, BigInteger Bcurve, BigInteger M, int B, boolean splittingMode) {
        int Mspan = 2 * B + 2;
        int width = 2 * Mspan + 1;
        BigInteger[][] W = new BigInteger[B + 2][width];
        BigInteger[] rowNeg1 = new BigInteger[width];

        BigInteger[] pSeed = initEdsSeed(x1, y1, A, Bcurve, M);
        BigInteger[] qSeed = initEdsSeed(x2, y2, A, Bcurve, M);

        BigInteger w1m1 = x2.subtract(x1).mod(M);
        for (BigInteger v : new BigInteger[]{pSeed[2], qSeed[2], w1m1}) {
            BigInteger g = v.gcd(M);
            if (splittingMode && g.compareTo(ONE) > 0 && g.compareTo(M) < 0) {
                return new Rank2NetResult(null, -4, g);
            }
            if (!g.equals(ONE)) return new Rank2NetResult(null, -1, null);
        }

        BigInteger w2PInv = pSeed[2].modInverse(M);
        BigInteger w2QInv = qSeed[2].modInverse(M);
        BigInteger w1m1Inv = w1m1.modInverse(M);
        BigInteger lam = y2.subtract(y1).mod(M).multiply(w1m1Inv).mod(M);
        BigInteger w21 = x1.shiftLeft(1).add(x2).subtract(lam.multiply(lam)).mod(M);

        int bestR = Integer.MAX_VALUE;
        BigInteger foundFac = null;

        BigInteger[] edsP = new BigInteger[Mspan + 1];
        for (int m = 0; m <= Math.min(5, Mspan); m++) edsP[m] = pSeed[m];
        for (int m = 6; m <= Mspan; m++) {
            if ((m & 1) == 1) {
                int k = m >> 1;
                edsP[m] = edsP[k + 2].multiply(edsP[k].pow(3))
                        .subtract(edsP[k - 1].multiply(edsP[k + 1].pow(3))).mod(M);
            } else {
                int k = m >> 1;
                edsP[m] = edsP[k].multiply(
                        edsP[k + 2].multiply(edsP[k - 1].multiply(edsP[k - 1]))
                                .subtract(edsP[k - 2].multiply(edsP[k + 1].multiply(edsP[k + 1]))))
                        .mod(M).multiply(w2PInv).mod(M);
            }
        }
        W[0][Mspan] = ZERO;
        for (int m = 1; m <= Mspan; m++) {
            W[0][Mspan + m] = edsP[m];
            W[0][Mspan - m] = M.subtract(edsP[m]).mod(M);
            if (splittingMode && m < bestR) {
                BigInteger g = edsP[m].gcd(M);
                if (g.compareTo(ONE) > 0 && g.compareTo(M) < 0) { bestR = m; foundFac = g; }
            }
        }

        BigInteger[] edsQ = new BigInteger[Math.max(6, B + 2)];
        for (int n = 0; n <= 5; n++) edsQ[n] = qSeed[n];
        for (int n = 6; n <= B + 1; n++) {
            if ((n & 1) == 1) {
                int k = n >> 1;
                edsQ[n] = edsQ[k + 2].multiply(edsQ[k].pow(3))
                        .subtract(edsQ[k - 1].multiply(edsQ[k + 1].pow(3))).mod(M);
            } else {
                int k = n >> 1;
                edsQ[n] = edsQ[k].multiply(
                        edsQ[k + 2].multiply(edsQ[k - 1].multiply(edsQ[k - 1]))
                                .subtract(edsQ[k - 2].multiply(edsQ[k + 1].multiply(edsQ[k + 1]))))
                        .mod(M).multiply(w2QInv).mod(M);
            }
        }
        for (int n = 1; n <= B + 1; n++) {
            W[n][Mspan] = edsQ[n];
            if (splittingMode && n < bestR) {
                BigInteger g = edsQ[n].gcd(M);
                if (g.compareTo(ONE) > 0 && g.compareTo(M) < 0) { bestR = n; foundFac = g; }
            }
        }

        W[1][Mspan] = ONE;
        W[1][Mspan + 1] = ONE;
        W[1][Mspan + 2] = w21;
        BigInteger w20Sq = pSeed[2].multiply(pSeed[2]).mod(M);
        W[1][Mspan + 3] = pSeed[3].subtract(w21.multiply(w20Sq)).mod(M).multiply(w1m1Inv).mod(M);

        for (int m = 4; m <= Mspan - 1; m++) {
            BigInteger denom = W[1][Mspan + m - 4];
            if (denom == null) break;
            BigInteger g = denom.gcd(M);
            if (!g.equals(ONE)) {
                if (splittingMode && g.compareTo(M) < 0 && m - 4 < bestR) { bestR = m - 4; foundFac = g; }
                break;
            }
            BigInteger num = W[1][Mspan + m - 1].multiply(W[1][Mspan + m - 3]).mod(M).multiply(w20Sq)
                    .subtract(pSeed[3].multiply(W[1][Mspan + m - 2].multiply(W[1][Mspan + m - 2]).mod(M)))
                    .mod(M);
            BigInteger val = num.multiply(denom.modInverse(M)).mod(M);
            W[1][Mspan + m] = val;
            if (splittingMode && m < bestR) {
                BigInteger gv = val.gcd(M);
                if (gv.compareTo(ONE) > 0 && gv.compareTo(M) < 0) { bestR = m; foundFac = gv; }
            }
        }

        rowNeg1[Mspan] = M.subtract(ONE).mod(M);
        for (int m = 1; m <= Mspan - 1; m++) {
            BigInteger wM1 = W[1][Mspan + m];
            if (wM1 == null) continue;
            BigInteger g = wM1.gcd(M);
            if (!g.equals(ONE)) {
                if (splittingMode && g.compareTo(M) < 0 && m < bestR) { bestR = m; foundFac = g; }
                continue;
            }
            BigInteger rhs = W[0][Mspan + m + 1].multiply(W[0][Mspan + m - 1])
                    .add(w1m1.multiply(W[0][Mspan + m].multiply(W[0][Mspan + m]).mod(M))).mod(M);
            BigInteger wMm1 = rhs.multiply(wM1.modInverse(M)).mod(M);
            rowNeg1[Mspan + m] = wMm1;
            W[1][Mspan - m] = M.subtract(wMm1).mod(M);
            rowNeg1[Mspan - m] = M.subtract(wM1).mod(M);
            if (splittingMode && m < bestR) {
                BigInteger gv = wMm1.gcd(M);
                if (gv.compareTo(ONE) > 0 && gv.compareTo(M) < 0) { bestR = m; foundFac = gv; }
            }
        }

        BigInteger w02Sq = qSeed[2].multiply(qSeed[2]).mod(M);
        for (int n = 1; n < B; n++) {
            if (splittingMode && n + 1 >= bestR) break;
            int lim = Mspan - 1 - n;
            for (int m = -lim; m <= lim; m++) {
                if (m == 0) continue;
                if (splittingMode && Math.max(Math.abs(m), n + 1) >= bestR) continue;

                int c = Mspan + m;
                BigInteger prevRowVal = (n == 1) ? W[0][c] : W[n - 1][c];
                BigInteger val = null;

                if (prevRowVal != null && W[n][c + 1] != null && W[n][c - 1] != null && W[n][c] != null) {
                    BigInteger g = prevRowVal.gcd(M);
                    if (g.equals(ONE)) {
                        BigInteger num = W[n][c + 1].multiply(W[n][c - 1])
                                .add(w1m1.multiply(W[n][c].multiply(W[n][c]).mod(M))).mod(M);
                        val = num.multiply(prevRowVal.modInverse(M)).mod(M);
                    } else if (splittingMode && g.compareTo(M) < 0) {
                        int rHit = Math.max(Math.abs(m), n - 1);
                        if (rHit < bestR) { bestR = rHit; foundFac = g; }
                    }
                }
                if (val == null && n >= 2) {
                    BigInteger d3 = (n == 2) ? rowNeg1[c] : W[n - 3][c];
                    BigInteger wNm2 = W[n - 2][c];
                    if (d3 != null && wNm2 != null && W[n][c] != null && W[n - 1][c] != null) {
                        if (d3.gcd(M).equals(ONE)) {
                            BigInteger num = W[n][c].multiply(wNm2).mod(M).multiply(w02Sq)
                                    .subtract(qSeed[3].multiply(W[n - 1][c].multiply(W[n - 1][c]).mod(M)))
                                    .mod(M);
                            val = num.multiply(d3.modInverse(M)).mod(M);
                        }
                    }
                }
                W[n + 1][c] = val;
                if (splittingMode && val != null) {
                    int rCur = Math.max(Math.abs(m), n + 1);
                    if (rCur < bestR) {
                        BigInteger gv = val.gcd(M);
                        if (gv.compareTo(ONE) > 0 && gv.compareTo(M) < 0) {
                            bestR = rCur; foundFac = gv;
                        }
                    }
                }
            }
        }
        return new Rank2NetResult(W, bestR == Integer.MAX_VALUE ? -1 : bestR, foundFac);
    }

    // -------------------------------------------------------------------------
    // 4. Probe 1: Stanica-Mulder-Hittmeir (arXiv:2606.13018 / 2611.06580)
    // -------------------------------------------------------------------------
    private static void runProbe1StanicaSieve() {
        System.out.println("=== PROBE 1A: Exact Verification of Genus-1 Overlap & Sharp |K(A,B)+1| <= 2*sqrt(ell) ===");
        Random rng = new Random(20261216L);
        int numN = 10;
        int checkedPairs = 0;
        double maxShiftedRatio = 0.0;
        double maxRawRatio = 0.0;
        int a = 1, b = 3;
        BigInteger repN = null;

        for (int ni = 0; ni < numN; ni++) {
            BigInteger[] pq = generateBalancedPair(64, rng);
            BigInteger N = pq[0].multiply(pq[1]);
            if (ni == 0) repN = N;

            for (int ell : PRIMES) {
                if (ell < 7 || ell > 2500) continue; // exact 364 primes 7 <= ell <= 2500
                int nMod = N.remainder(BigInteger.valueOf(ell)).intValue();
                if (nMod == 0) continue;
                int A = (int) ((4L * a * nMod) % ell);
                int B = (int) ((4L * b * nMod) % ell);
                if (A == 0 || B == 0 || A == B) continue;

                int cntA = 0, cntB = 0, cntInter = 0, cntUnion = 0, K = 0;
                for (int z = 0; z < ell; z++) {
                    int z2 = (int) (((long) z * z) % ell);
                    int cA = legendreInt((z2 - A + ell) % ell, ell);
                    int cB = legendreInt((z2 - B + ell) % ell, ell);
                    boolean inA = (cA >= 0);
                    boolean inB = (cB >= 0);
                    if (inA) cntA++;
                    if (inB) cntB++;
                    if (inA && inB) cntInter++;
                    if (inA || inB) cntUnion++;
                    K += cA * cB;
                }

                int chiA = legendreInt(A, ell);
                int chiB = legendreInt(B, ell);
                if (cntA != (ell + chiA) / 2 || cntB != (ell + chiB) / 2) {
                    throw new AssertionError("Single quadratic-image size mismatch at ell=" + ell);
                }

                int eA = 1 + chiA, eB = 1 + chiB;
                int chiAB = legendreInt((A - B + ell) % ell, ell);
                int chiBA = legendreInt((B - A + ell) % ell, ell);
                int numInter = ell - 2 + K + eA * (1 + chiAB) + eB * (1 + chiBA);
                int numUnion = 3 * ell - 2 - K + eA * (1 - chiAB) + eB * (1 - chiBA);
                if (numInter % 4 != 0 || numInter / 4 != cntInter
                        || numUnion % 4 != 0 || numUnion / 4 != cntUnion) {
                    throw new AssertionError("Exact genus-1 intersection/union identity failed at ell=" + ell);
                }

                // Exact projective genus-1 Hasse-Weil bound: K(A,B) = -1 - t_E => |K(A,B) + 1| <= 2*sqrt(ell)
                double denom = 2.0 * Math.sqrt(ell);
                double shiftedRatio = Math.abs(K + 1) / denom;
                double rawRatio = Math.abs(K) / denom;
                if (Math.abs(K + 1) > denom + 1e-9) {
                    throw new AssertionError("Sharp Hasse-Weil bound |K+1| <= 2*sqrt(ell) violated at ell=" + ell);
                }
                if (shiftedRatio > maxShiftedRatio) maxShiftedRatio = shiftedRatio;
                if (rawRatio > maxRawRatio) maxRawRatio = rawRatio;
                checkedPairs++;
            }
        }
        System.out.printf("  Verified exact |H_a|, |H_a cap H_b|, |H_a cup H_b| across %d N x 364 primes (7 <= ell <= 2500; %d total) [PASS]%n",
                numN, checkedPairs);
        System.out.printf("  Max sharp shifted |K(A,B)+1| / (2*sqrt(ell)) = %.4f (<= 1.0000) | raw |K|/(2*sqrt(ell)) = %.4f%n%n",
                maxShiftedRatio, maxRawRatio);

        System.out.println("=== PROBE 1B: Cumulative Quadratic-Image Sieve Scaling (Effective Exponent Shift Delta_gamma) ===");
        System.out.println("  Sieve X | Primes | log2(Primorial M) | -log2(SurvFrac rho) | Eff Shift Delta_gamma | Theory ln2/ln(ln M)");
        System.out.println("  --------+--------+-------------------+---------------------+-----------------------+--------------------");
        for (int X : new int[]{20, 50, 100, 200, 500, 1000, 2000, 5000}) {
            double log2M = 0.0, negLog2Rho = 0.0;
            int cnt = 0;
            for (int ell : PRIMES) {
                if (ell < 3) continue;
                if (ell > X) break;
                int nMod = repN.remainder(BigInteger.valueOf(ell)).intValue();
                if (nMod == 0) continue;
                int sizeH = (ell + legendreInt((int) ((4L * nMod) % ell), ell)) / 2;
                log2M += Math.log(ell) / Math.log(2.0);
                negLog2Rho += -Math.log((double) sizeH / ell) / Math.log(2.0);
                cnt++;
            }
            double lnM = log2M * Math.log(2.0);
            System.out.printf("   %5d  |  %4d  |     %8.1f b    |      %8.2f b     |        %.4f         |       %.4f%n",
                    X, cnt, log2M, negLog2Rho, negLog2Rho / log2M, Math.log(2.0) / Math.log(lnM));
        }
        System.out.flush();
    }

    // -------------------------------------------------------------------------
    // 5. Probe 2A (Matched Curve) & Probe 2B (Single-Curve Blind Rank-2 Net)
    // -------------------------------------------------------------------------
    private static void runProbe2StangeNets() {
        System.out.println("\n=== PROBE 2A: Matched-Curve Stange Rank-1 Ladder (1 init inv + inv-free loop) vs. Montgomery ===");
        System.out.println("  Modulus | Scalar | Stange Mults/bit | Montg Mults/bit | Stange / Montg | Stange ms | Montg ms");
        System.out.println("  --------+--------+------------------+-----------------+----------------+-----------+---------");

        Random rng = new Random(20261217L);
        int reps = 40;
        for (int bits : new int[]{64, 128, 256}) {
            BigInteger[] pq = generateBalancedPair(bits, rng);
            BigInteger N = pq[0].multiply(pq[1]);
            MatchedCurve mc = buildMatchedMontgomeryWeierstrass(N, rng);
            BigInteger scalar = new BigInteger(64, rng).setBit(63);

            long[] mStange = {0L};
            long t0 = System.nanoTime();
            BigInteger sink1 = ZERO;
            for (int r = 0; r < reps; r++) {
                sink1 = sink1.xor(stangeRank1Net(mc.xW(), mc.yW(), mc.aW(), mc.bW(), N, scalar, mStange));
            }
            double msStange = (System.nanoTime() - t0) / 1e6;

            long[] mMont = {0L};
            long t1 = System.nanoTime();
            BigInteger sink2 = ZERO;
            for (int r = 0; r < reps; r++) {
                sink2 = sink2.xor(montgomeryLadderZ(mc.xM(), mc.a24(), N, scalar, mMont));
            }
            double msMont = (System.nanoTime() - t1) / 1e6;
            if (sink1.equals(BigInteger.valueOf(-999)) && sink2.equals(BigInteger.valueOf(-999))) System.out.print("");

            double smpb = (double) mStange[0] / (reps * 63.0);
            double mmpb = (double) mMont[0] / (reps * 64.0);
            System.out.printf("   %3d b  |  64 b  |      %5.1f       |      %5.1f      |     %.2fx      |   %6.2f  |  %6.2f%n",
                    bits, smpb, mmpb, smpb / mmpb, msStange, msMont);
        }

        System.out.println("\n=== PROBE 2B: Single-Curve Blind Rank-2 Elliptic Net W(m, n) mod N (Fixed Box Radius Bmax = 2.5*2^{(b-0.5)/4}) ===");
        System.out.println("  (Strict attribution: Setup-GCD hits separated from Net-Splits; B* is a 2D box radius so table work = Theta((B*)^2) ~ N^{1/2})");
        System.out.println("  Bits | Trials | NetSplit | SetupGCD | Timeout | Bmax | NetAvgB* | NetMedB* | NetMaxB* | NetAvgB*/2^{(b-0.5)/4} |   ms");
        System.out.println("  -----+--------+----------+----------+---------+------+----------+----------+----------+------------------------+-------");

        // Outcome encoding: >0 = NET_SPLIT radius B*; -2 = SETUP_DX_GCD; -3 = SETUP_DISC_GCD; -4 = SEED_Y_GCD; -1 = TIMEOUT
        for (int bits : new int[]{24, 28, 32}) {
            int trials = (bits <= 28) ? 30 : 20;
            double n14 = Math.pow(2.0, (bits - 0.5) / 4.0);
            int Bmax = Math.max(48, (int) Math.ceil(2.5 * n14));

            long t0 = System.nanoTime();
            int[] outcomes = IntStream.range(0, trials).parallel().map(idx -> {
                Random lrng = new Random(88881L + bits * 1009L + idx * 7919L);
                BigInteger[] pq = generateBalancedPair(bits, lrng);
                BigInteger N = pq[0].multiply(pq[1]);

                while (true) {
                    BigInteger x1 = BigInteger.valueOf(2 + lrng.nextInt(500));
                    BigInteger y1 = BigInteger.valueOf(3 + lrng.nextInt(500));
                    BigInteger x2 = x1.add(BigInteger.valueOf(1 + lrng.nextInt(500)));
                    BigInteger y2 = BigInteger.valueOf(3 + lrng.nextInt(500));
                    BigInteger dx = x2.subtract(x1).mod(N);
                    BigInteger gDx = dx.gcd(N);
                    if (gDx.compareTo(ONE) > 0 && gDx.compareTo(N) < 0) return -2; // SETUP_DX_GCD
                    if (!gDx.equals(ONE)) continue;

                    BigInteger rhs1 = y1.multiply(y1).subtract(x1.pow(3)).mod(N);
                    BigInteger rhs2 = y2.multiply(y2).subtract(x2.pow(3)).mod(N);
                    BigInteger A = rhs2.subtract(rhs1).mod(N).multiply(dx.modInverse(N)).mod(N);
                    BigInteger B = rhs1.subtract(A.multiply(x1)).mod(N);
                    BigInteger disc = FOUR.multiply(A.pow(3)).add(BigInteger.valueOf(27).multiply(B.multiply(B))).mod(N);
                    BigInteger gDisc = disc.gcd(N);
                    if (gDisc.compareTo(ONE) > 0 && gDisc.compareTo(N) < 0) return -3; // SETUP_DISC_GCD
                    if (!gDisc.equals(ONE)) continue;
                    BigInteger gY1 = y1.shiftLeft(1).gcd(N);
                    if (gY1.compareTo(ONE) > 0 && gY1.compareTo(N) < 0) return -4; // SEED_Y_GCD
                    if (!gY1.equals(ONE)) continue;
                    BigInteger gY2 = y2.shiftLeft(1).gcd(N);
                    if (gY2.compareTo(ONE) > 0 && gY2.compareTo(N) < 0) return -4; // SEED_Y_GCD
                    if (!gY2.equals(ONE)) continue;

                    Rank2NetResult res = buildRank2Net(x1, y1, x2, y2, A, B, N, Bmax, true);
                    if (res.factor() != null && res.factor().compareTo(ONE) > 0
                            && res.factor().compareTo(N) < 0
                            && N.remainder(res.factor()).signum() == 0) {
                        return res.bestSplitR();
                    }
                    return -1; // TIMEOUT
                }
            }).toArray();
            long ms = (System.nanoTime() - t0) / 1_000_000L;

            int netSplits = 0, setupGcds = 0, timeouts = 0, maxR = 0;
            double sumR = 0;
            int[] splitVals = new int[trials];
            for (int code : outcomes) {
                if (code > 0) {
                    splitVals[netSplits++] = code;
                    sumR += code;
                    if (code > maxR) maxR = code;
                } else if (code == -2 || code == -3 || code == -4) {
                    setupGcds++;
                } else {
                    timeouts++;
                }
            }
            int netAttempted = trials - setupGcds;
            Arrays.sort(splitVals, 0, netSplits);
            double avgR = (netSplits > 0) ? (sumR / netSplits) : Double.NaN;
            int medR = (netSplits > 0) ? splitVals[netSplits / 2] : -1;
            System.out.printf("   %2d  |   %2d   |   %2d/%2d  |    %2d    |    %2d   | %4d |  %6.1f  |   %4d   |   %4d   |      %.4f      | %6d%n",
                    bits, trials, netSplits, netAttempted, setupGcds, timeouts, Bmax, avgR, medR, maxR, avgR / n14, ms);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 6. Probe 3A (EDS MI Upper Bounds) & 3B (Hasse-Weil vs. Sato-Tate)
    // -------------------------------------------------------------------------
    private static void runProbe3PseudorandomAndHasseWeil() {
        System.out.println("\n=== PROBE 3A: Rank-1 Elliptic-Net Subgroup-Residue MI Upper-Bound Audit (60-bit N, T = 16,384) ===");
        Random rng = new Random(20261218L);
        BigInteger[] pq = generateBalancedPair(60, rng);
        BigInteger N = pq[0].multiply(pq[1]);
        long nLong = N.longValueExact();
        BigInteger x1 = BigInteger.valueOf(11), y1 = BigInteger.valueOf(17), A = BigInteger.valueOf(5);
        BigInteger B = y1.multiply(y1).subtract(x1.pow(3)).subtract(A.multiply(x1)).mod(N);

        int T = 16_384;
        BigInteger[] eds = new BigInteger[T + 1];
        BigInteger[] seed = initEdsSeed(x1, y1, A, B, N);
        System.arraycopy(seed, 0, eds, 0, 6);
        BigInteger w2Inv = eds[2].modInverse(N);
        for (int n = 6; n <= T; n++) {
            if ((n & 1) == 1) {
                int k = n >> 1;
                eds[n] = eds[k + 2].multiply(eds[k].pow(3))
                        .subtract(eds[k - 1].multiply(eds[k + 1].pow(3))).mod(N);
            } else {
                int k = n >> 1;
                eds[n] = eds[k].multiply(
                        eds[k + 2].multiply(eds[k - 1].multiply(eds[k - 1]))
                                .subtract(eds[k - 2].multiply(eds[k + 1].multiply(eds[k + 1]))))
                        .mod(N).multiply(w2Inv).mod(N);
            }
        }

        String[] names = {"Jacobi(W(n), N)", "LSB(W(n))", "Top-3-bit W(n)"};
        int[] bins = {2, 2, 8};
        int[][] feats = new int[3][T];
        double nDbl = (double) nLong;
        for (int n = 1; n <= T; n++) {
            long w = eds[n].longValueExact();
            feats[0][n - 1] = (jacobiLong(w, nLong) >= 0) ? 1 : 0;
            feats[1][n - 1] = (int) (w & 1L);
            feats[2][n - 1] = Math.min(7, (int) ((w / nDbl) * 8.0));
        }

        int[] mods = {2, 3, 5, 7};
        System.out.println("  (12 total tests; plug-in null bias = (K-1)(M-1)/(2*T*ln2); Bonferroni 1% |z| ~ 3.3)");
        System.out.println("  EDS Observable    |  m=2 z   |  m=3 z   |  m=5 z   |  m=7 z   | max MI (bits) | m=7 NullBias");
        System.out.println("  ------------------+----------+----------+----------+----------+---------------+-------------");
        for (int fi = 0; fi < names.length; fi++) {
            double[] zs = new double[mods.length];
            double maxMi = 0;
            for (int mi = 0; mi < mods.length; mi++) {
                int m = mods[mi];
                int[] res = new int[T];
                for (int n = 1; n <= T; n++) res[n - 1] = n % m;
                double[] st = computeMiAndZ(feats[fi], bins[fi], res, m);
                zs[mi] = st[1];
                maxMi = Math.max(maxMi, st[0]);
            }
            double biasM7 = ((bins[fi] - 1.0) * (7.0 - 1.0)) / (2.0 * T * Math.log(2.0));
            System.out.printf("  %-17s | %+7.2f  | %+7.2f  | %+7.2f  | %+7.2f  |   %.6f    |   %.6f%n",
                    names[fi], zs[0], zs[1], zs[2], zs[3], maxMi, biasM7);
        }

        System.out.println("\n=== PROBE 3B: Generic Hasse-Weil |a_p|/2^{(b-0.5)/4} vs. Sato-Tate (8/(3*pi)=0.8488) & CM Collapse ===");
        System.out.println("  Bits | Trials | Generic Avg |a_p| | |a_p| / 2^{(b-0.5)/4} | Supersing (p=3 mod 4) |a_p| |  ms");
        System.out.println("  -----+--------+-------------------+-----------------------+-----------------------------+-----");
        for (int bits : new int[]{32, 38, 44, 48}) {
            int trials = 25;
            double n14 = Math.pow(2.0, (bits - 0.5) / 4.0);
            long t0 = System.nanoTime();
            double[][] vals = IntStream.range(0, trials).parallel().mapToObj(i -> {
                Random lrng = new Random(55551L + bits * 997L + i * 7919L);
                BigInteger p = generatePrimeMod4(bits / 2, 3, lrng);
                long pL = p.longValueExact();
                BigInteger A1 = BigInteger.valueOf(3 + lrng.nextInt(1000));
                BigInteger B1 = BigInteger.valueOf(7 + lrng.nextInt(1000));
                long hGen = countPointsBSGS(A1, B1, pL);
                long apGen = Math.abs((pL + 1L) - hGen);
                long hSs = countPointsBSGS(p.subtract(ONE), ZERO, pL);
                long apSs = Math.abs((pL + 1L) - hSs);
                return new double[]{apGen, apSs};
            }).toArray(double[][]::new);
            long ms = (System.nanoTime() - t0) / 1_000_000L;

            double sumGen = 0, sumSs = 0;
            for (double[] v : vals) { sumGen += v[0]; sumSs += v[1]; }
            System.out.printf("   %2d  |   %2d   |     %9.1f     |     %.4f      |             %.1f             | %4d%n",
                    bits, trials, sumGen / trials, (sumGen / trials) / n14, sumSs / trials, ms);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 7. Startup Self-Checks (Matched Montgomery + Stange Rank-1 & Rank-2)
    // -------------------------------------------------------------------------
    private static void runSelfChecks() {
        int pTest = 1009;
        BigInteger A = BigInteger.valueOf(13), B = BigInteger.valueOf(29);
        long bfPts = pTest + 1L;
        for (int x = 0; x < pTest; x++) {
            long rhs = ((long) x * x % pTest * x + 13L * x + 29L) % pTest;
            bfPts += legendreInt(rhs, pTest);
        }
        long bsgsPts = countPointsBSGS(A, B, pTest);
        if (bfPts != bsgsPts) throw new AssertionError("Point count mismatch: bf=" + bfPts + ", bsgs=" + bsgsPts);

        // Matched Montgomery vs. Stange Rank-1 vs. exact affine [n]P == O over F_101
        BigInteger pSmall = BigInteger.valueOf(101);
        Random rng = new Random(1234L);
        MatchedCurve mc = buildMatchedMontgomeryWeierstrass(pSmall, rng);
        Point P = new Point(mc.xW(), mc.yW(), false);

        long[] dummy = {0L};
        int zeroHits1 = 0;
        for (int n = 1; n <= 120; n++) {
            boolean isO = ecMulFp(P, n, mc.aW(), pSmall).inf();
            BigInteger wn = stangeRank1Net(mc.xW(), mc.yW(), mc.aW(), mc.bW(), pSmall, BigInteger.valueOf(n), dummy);
            BigInteger zn = montgomeryLadderZ(mc.xM(), mc.a24(), pSmall, BigInteger.valueOf(n), dummy);
            if ((wn.signum() == 0) != isO || (zn.signum() == 0) != isO) {
                throw new AssertionError("Matched ladder mismatch at n=" + n + ": isO=" + isO + ", W=" + wn + ", Z=" + zn);
            }
            if (isO) zeroHits1++;
        }

        // Rank-2 Elliptic Net vs. exact affine mP + nQ == O over F_101
        Point Q;
        do { Q = samplePointFp(mc.aW(), mc.bW(), pSmall, rng); }
        while (Q == null || Q.x().equals(P.x()) || Q.y().signum() == 0);

        int Bbox = 12;
        Rank2NetResult net = buildRank2Net(P.x(), P.y(), Q.x(), Q.y(), mc.aW(), mc.bW(), pSmall, Bbox, false);
        int Mspan = 2 * Bbox + 2;
        int checkedCells = 0, zeroHits2 = 0;
        for (int n = 0; n <= Bbox; n++) {
            for (int m = -Bbox; m <= Bbox; m++) {
                BigInteger val = net.upperGrid()[n][Mspan + m];
                if (val == null) continue;
                Point comb = ecAddFp(ecMulFp(P, m, mc.aW(), pSmall), ecMulFp(Q, n, mc.aW(), pSmall), mc.aW(), pSmall);
                boolean isO = comb.inf();
                if ((val.signum() == 0) != isO) {
                    throw new AssertionError("Rank-2 net zero mismatch at (" + m + "," + n + ")");
                }
                checkedCells++;
                if (isO && (m != 0 || n != 0)) zeroHits2++;
            }
        }
        System.out.printf("Self-checks: BSGS #E(F_1009)=%d, Matched Stange==Montg==Affine (%d zeros), Rank-2 Net (%d cells, %d zeros) [PASS]%n%n",
                bsgsPts, zeroHits1, checkedCells, zeroHits2);
        System.out.flush();
    }

    // -------------------------------------------------------------------------
    // 8. Utilities
    // -------------------------------------------------------------------------
    private static double[] computeMiAndZ(int[] feat, int kBins, int[] res, int mBins) {
        int T = feat.length;
        int[][] cnt = new int[kBins][mBins];
        int[] rSum = new int[kBins], cSum = new int[mBins];
        for (int i = 0; i < T; i++) { cnt[feat[i]][res[i]]++; rSum[feat[i]]++; cSum[res[i]]++; }
        double mi = 0, chi2 = 0;
        int actR = 0;
        for (int k = 0; k < kBins; k++) if (rSum[k] > 0) actR++;
        int df = Math.max(1, (actR - 1) * (mBins - 1));
        for (int k = 0; k < kBins; k++) {
            if (rSum[k] == 0) continue;
            for (int r = 0; r < mBins; r++) {
                if (cSum[r] == 0) continue;
                double exp = (double) rSum[k] * cSum[r] / T;
                int obs = cnt[k][r];
                chi2 += (obs - exp) * (obs - exp) / exp;
                if (obs > 0) mi += ((double) obs / T) * (Math.log((double) T * obs / ((double) rSum[k] * cSum[r])) / Math.log(2.0));
            }
        }
        return new double[]{mi, (chi2 - df) / Math.sqrt(2.0 * df)};
    }

    private static int jacobiLong(long a, long n) {
        a %= n; if (a < 0) a += n;
        int res = 1;
        while (a != 0) {
            int tz = Long.numberOfTrailingZeros(a); a >>>= tz;
            if ((tz & 1) == 1 && ((n & 7L) == 3 || (n & 7L) == 5)) res = -res;
            long t = a; a = n; n = t;
            if ((a & 3L) == 3 && (n & 3L) == 3) res = -res;
            a %= n;
        }
        return (n == 1) ? res : 0;
    }

    private static int legendreInt(long aIn, int p) {
        long a = aIn % p; if (a < 0) a += p;
        if (a == 0) return 0;
        long res = 1L, base = a; int exp = (p - 1) >>> 1;
        while (exp > 0) {
            if ((exp & 1) == 1) res = (res * base) % p;
            base = (base * base) % p; exp >>>= 1;
        }
        return (res == 1L) ? 1 : -1;
    }

    private static int sqrtModPrimeInt(int a, int p) {
        if (a == 0) return 0;
        if ((p & 3) == 3) return (int) modPowLong(a, (p + 1) >>> 2, p);
        int pm1 = p - 1, S = Integer.numberOfTrailingZeros(pm1), Q = pm1 >>> S, z = 2;
        while (legendreInt(z, p) != -1) z++;
        int M = S;
        long c = modPowLong(z, Q, p), t = modPowLong(a, Q, p), R = modPowLong(a, (Q + 1) >>> 1, p);
        while (t != 1L) {
            int i = 1; long tt = (t * t) % p;
            while (tt != 1L) { tt = (tt * tt) % p; i++; }
            long b = modPowLong(c, 1L << (M - i - 1), p);
            M = i; c = (b * b) % p; t = (t * c) % p; R = (R * b) % p;
        }
        return (int) R;
    }

    private static long modPowLong(long base, long exp, long mod) {
        long res = 1L, cur = base % mod, e = exp;
        while (e > 0) { if ((e & 1L) == 1L) res = (res * cur) % mod; cur = (cur * cur) % mod; e >>>= 1; }
        return res;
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

    private static BigInteger generatePrimeMod4(int bits, int rem4, Random rng) {
        while (true) {
            BigInteger p = BigInteger.probablePrime(bits, rng);
            if ((p.intValue() & 3) == rem4) return p;
        }
    }

    private static int[] sievePrimes(int limit) {
        boolean[] comp = new boolean[limit + 1];
        int cnt = 0;
        for (int i = 2; i <= limit; i++) {
            if (!comp[i]) {
                cnt++;
                if ((long) i * i <= limit) for (int j = i * i; j <= limit; j += i) comp[j] = true;
            }
        }
        int[] p = new int[cnt];
        int idx = 0;
        for (int i = 2; i <= limit; i++) if (!comp[i]) p[idx++] = i;
        return p;
    }

    public static void main(String[] args) {
        runSelfChecks();
        runProbe1StanicaSieve();
        runProbe2StangeNets();
        runProbe3PseudorandomAndHasseWeil();
    }
}
