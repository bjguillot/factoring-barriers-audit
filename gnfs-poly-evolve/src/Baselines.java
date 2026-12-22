import java.math.BigInteger;
import java.util.Random;

/**
 * Baselines (JDK 21+, tested on JDK 27)
 *
 * Implements two verified textbook GNFS polynomial-selection baselines on a
 * deterministic benchmark suite of 256-bit and 512-bit balanced semiprimes:
 *   1. Exact Montgomery degree-(2,2) via Plucker minors + 2D Gauss reduction
 *   2. Non-monic Kleinjung-style degree-(4,1) via 4th-root base-(c0, c1) expansion
 *      with center translation and linear rotation
 *
 * Run default (5 moduli per bit-size) or pass --full for 10 moduli per bit-size.
 */
public final class Baselines {

    private static final BigInteger ZERO = BigInteger.ZERO;
    private static final BigInteger ONE  = BigInteger.ONE;
    private static final BigInteger TWO  = BigInteger.TWO;
    private static final BigInteger FOUR = BigInteger.valueOf(4);

    // -------------------------------------------------------------------------
    // 1. Deterministic Balanced Semiprime Generator
    // -------------------------------------------------------------------------
    public static BigInteger[] generateBalancedSemiprimes(int totalBits, int count, long seed) {
        Random rng = new Random(seed ^ (totalBits * 0x9E3779B97F4A7C15L));
        int halfBits = totalBits / 2;
        BigInteger[] out = new BigInteger[count];
        for (int i = 0; i < count; i++) {
            while (true) {
                BigInteger p = BigInteger.probablePrime(halfBits, rng);
                BigInteger q = BigInteger.probablePrime(halfBits, rng);
                if (p.equals(q)) continue;
                BigInteger N = p.multiply(q);
                if (N.bitLength() == totalBits) {
                    out[i] = N;
                    break;
                }
            }
        }
        return out;
    }

    // -------------------------------------------------------------------------
    // 2. Number-Theoretic Helpers (Tonelli-Shanks, 4th Roots, ExtGCD, Shifts)
    // -------------------------------------------------------------------------
    public static BigInteger sqrtModPrime(BigInteger aIn, BigInteger p) {
        BigInteger a = aIn.mod(p);
        if (a.signum() == 0) return ZERO;
        BigInteger pMinus1 = p.subtract(ONE);
        if (!a.modPow(pMinus1.shiftRight(1), p).equals(ONE)) return null;

        // Fast path: p == 3 (mod 4)
        if (p.testBit(1)) {
            return a.modPow(p.add(ONE).shiftRight(2), p);
        }

        // Tonelli-Shanks: p - 1 = Q * 2^S
        int S = pMinus1.getLowestSetBit();
        BigInteger Q = pMinus1.shiftRight(S);
        BigInteger z = TWO;
        while (!z.modPow(pMinus1.shiftRight(1), p).equals(pMinus1)) {
            z = z.add(ONE);
        }
        int M = S;
        BigInteger c = z.modPow(Q, p);
        BigInteger t = a.modPow(Q, p);
        BigInteger R = a.modPow(Q.add(ONE).shiftRight(1), p);

        while (!t.equals(ONE)) {
            int i = 1;
            BigInteger tt = t.multiply(t).mod(p);
            while (!tt.equals(ONE)) {
                tt = tt.multiply(tt).mod(p);
                i++;
            }
            BigInteger b = c.modPow(ONE.shiftLeft(M - i - 1), p);
            M = i;
            c = b.multiply(b).mod(p);
            t = t.multiply(c).mod(p);
            R = R.multiply(b).mod(p);
        }
        if (!R.multiply(R).mod(p).equals(a)) {
            throw new AssertionError("Tonelli-Shanks self-check failed");
        }
        return R;
    }

    public static BigInteger fourthRootModPrime(BigInteger aIn, BigInteger p) {
        BigInteger y = sqrtModPrime(aIn, p);
        if (y == null) return null;
        BigInteger r = sqrtModPrime(y, p);
        if (r == null) r = sqrtModPrime(p.subtract(y), p);
        if (r != null && !r.modPow(FOUR, p).equals(aIn.mod(p))) {
            throw new AssertionError("4th-root self-check failed");
        }
        return r;
    }

    private static BigInteger[] extGcd(BigInteger a, BigInteger b) {
        BigInteger oldR = a, r = b;
        BigInteger oldS = ONE, s = ZERO;
        BigInteger oldT = ZERO, t = ONE;
        while (r.signum() != 0) {
            BigInteger[] qr = oldR.divideAndRemainder(r);
            oldR = r; r = qr[1];
            BigInteger ns = oldS.subtract(qr[0].multiply(s)); oldS = s; s = ns;
            BigInteger nt = oldT.subtract(qr[0].multiply(t)); oldT = t; t = nt;
        }
        if (oldR.signum() < 0) {
            oldR = oldR.negate(); oldS = oldS.negate(); oldT = oldT.negate();
        }
        return new BigInteger[]{oldR, oldS, oldT};
    }

    private static BigInteger roundedDiv(BigInteger num, BigInteger den) {
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        BigInteger half = den.shiftRight(1);
        return (num.signum() >= 0) ? num.add(half).divide(den) : num.subtract(half).divide(den);
    }

    private static BigInteger divideExact(BigInteger num, BigInteger den) {
        BigInteger[] qr = num.divideAndRemainder(den);
        if (qr[1].signum() != 0) {
            throw new AssertionError("Exact division failed: remainder = " + qr[1]);
        }
        return qr[0];
    }

    /** Integer nth root floor(n^(1/k)) via Newton iteration. */
    private static BigInteger nthRootFloor(BigInteger n, int k) {
        int bits = (n.bitLength() + k - 1) / k;
        BigInteger x = ONE.shiftLeft(bits);
        BigInteger kBig = BigInteger.valueOf(k);
        BigInteger km1 = BigInteger.valueOf(k - 1);
        while (true) {
            BigInteger xPow = x.pow(k - 1);
            BigInteger next = km1.multiply(x).add(n.divide(xPow)).divide(kBig);
            if (next.compareTo(x) >= 0) return x;
            x = next;
        }
    }

    /** Exact polynomial translation F(x + t) for ascending-degree coefficients. */
    public static BigInteger[] translatePoly(BigInteger[] f, BigInteger t) {
        if (t.signum() == 0) return f.clone();
        BigInteger[] h = f.clone();
        int d = h.length - 1;
        for (int i = 0; i < d; i++) {
            for (int j = d - 1; j >= i; j--) {
                h[j] = h[j].add(h[j + 1].multiply(t));
            }
        }
        return h;
    }

    private static BigInteger dot3(BigInteger[] u, BigInteger[] v) {
        return u[0].multiply(v[0]).add(u[1].multiply(v[1])).add(u[2].multiply(v[2]));
    }

    /** Exact 2D Lagrange/Gauss reduction in Z^3. */
    private static void gaussReduce2D(BigInteger[] v1, BigInteger[] v2) {
        BigInteger n1 = dot3(v1, v1);
        BigInteger n2 = dot3(v2, v2);
        while (true) {
            if (n2.compareTo(n1) < 0) {
                for (int i = 0; i < 3; i++) {
                    BigInteger tmp = v1[i]; v1[i] = v2[i]; v2[i] = tmp;
                }
                BigInteger tn = n1; n1 = n2; n2 = tn;
            }
            if (n1.signum() == 0) break;
            BigInteger d12 = dot3(v1, v2);
            if (d12.abs().shiftLeft(1).compareTo(n1) <= 0) break;
            BigInteger mu = roundedDiv(d12, n1);
            if (mu.signum() == 0) break;
            for (int i = 0; i < 3; i++) v2[i] = v2[i].subtract(mu.multiply(v1[i]));
            n2 = dot3(v2, v2);
        }
    }

    private static BigInteger[] normalizeLeadSign(BigInteger[] c) {
        if (c[c.length - 1].signum() < 0) {
            BigInteger[] out = new BigInteger[c.length];
            for (int i = 0; i < c.length; i++) out[i] = c[i].negate();
            return out;
        }
        return c;
    }

    private static BigInteger nearestCongruent(BigInteger target, BigInteger rem, BigInteger mod) {
        BigInteger k = roundedDiv(target.subtract(rem), mod);
        return rem.add(k.multiply(mod));
    }

    // -------------------------------------------------------------------------
    // 3. Baseline 1: Exact Montgomery Degree-(2, 2)
    // -------------------------------------------------------------------------
    public record BaselineResult(GnfsPolyScorer.PolyPair pair, GnfsPolyScorer.ScoreReport score) {}

    public static BaselineResult montgomeryDeg22(
            BigInteger N, int numPrimes, GnfsPolyScorer.MurphyParams mp) {
        BigInteger sqrtN = N.sqrt();
        BaselineResult best = null;

        for (int trial = 0; trial < numPrimes; trial++) {
            // Sweep c0 around kappa * sqrt(N) for kappa in [0.5, 2.0]
            long numK = 500 + (1500L * trial) / Math.max(1, numPrimes - 1);
            BigInteger c0 = sqrtN.multiply(BigInteger.valueOf(numK))
                    .divide(BigInteger.valueOf(1000))
                    .nextProbablePrime();

            BigInteger c1 = null;
            for (int tries = 0; tries < 20; tries++) {
                c1 = sqrtModPrime(N, c0);
                if (c1 != null) break;
                c0 = c0.nextProbablePrime();
            }
            if (c1 == null) continue;
            if (c1.shiftLeft(1).compareTo(c0) > 0) c1 = c0.subtract(c1);

            BigInteger c2 = divideExact(c1.multiply(c1).subtract(N), c0);

            // Primitive Z-basis of Lambda_perp = {v in Z^3 : c2*v2 - c1*v1 + c0*v0 = 0}
            // Stored in ascending degree order: v = [v0, v1, v2]
            BigInteger[] eg = extGcd(c0, c1.negate()); // eg[1]*c0 - eg[2]*c1 = g
            BigInteger g = eg[0];
            BigInteger u = eg[1];
            BigInteger w = eg[2];

            BigInteger[] v1 = {c1.divide(g), c0.divide(g), ZERO};
            BigInteger[] v2 = {u.multiply(c2).negate(), w.multiply(c2).negate(), g};
            gaussReduce2D(v1, v2);

            BigInteger[] f = normalizeLeadSign(v1);
            BigInteger[] h = normalizeLeadSign(v2);
            GnfsPolyScorer.PolyPair pair = new GnfsPolyScorer.PolyPair(f, h);
            GnfsPolyScorer.ScoreReport rep = GnfsPolyScorer.score(pair, N, 2, 2, 1L, mp);
            if (rep.valid() && (best == null || rep.murphyE() > best.score().murphyE())) {
                best = new BaselineResult(pair, rep);
            }
        }
        return best;
    }

    // -------------------------------------------------------------------------
    // 4. Baseline 2: Kleinjung-Style Non-Monic Degree-(4, 1)
    // -------------------------------------------------------------------------
    public static BaselineResult kleinjungNonMonicDeg41(
            BigInteger N, int numCandidates, GnfsPolyScorer.MurphyParams mp) {
        BigInteger root5 = nthRootFloor(N, 5);
        int[] skewTargets = {1, 4, 16, 64};
        long[] smoothMults = {60, 120, 210, 420, 840};
        BaselineResult best = null;

        for (int trial = 0; trial < numCandidates; trial++) {
            int skew = skewTargets[trial % skewTargets.length];
            long sm = smoothMults[(trial / skewTargets.length) % smoothMults.length];

            // Choose smooth-scaled a4 ~ N^(1/5) / s^2 and prime c1 ~ N^(1/5) / sqrt(s)
            BigInteger a4Target = root5.multiply(BigInteger.valueOf(80 + (trial * 17L) % 60))
                    .divide(BigInteger.valueOf(100L * skew * skew));
            BigInteger a4 = a4Target.divide(BigInteger.valueOf(sm)).max(ONE)
                    .multiply(BigInteger.valueOf(sm));

            BigInteger c0Est = nthRootFloor(N.divide(a4), 4);
            BigInteger c1Start = c0Est.divide(BigInteger.valueOf(skew))
                    .multiply(BigInteger.valueOf(75 + (trial * 13L) % 50))
                    .divide(BigInteger.valueOf(100))
                    .max(BigInteger.valueOf(101));

            BigInteger c1 = c1Start.nextProbablePrime();
            BigInteger r = null;
            for (int tries = 0; tries < 30; tries++) {
                if (a4.mod(c1).signum() != 0 && N.mod(c1).signum() != 0) {
                    BigInteger rhs = N.multiply(a4.modInverse(c1)).mod(c1);
                    r = fourthRootModPrime(rhs, c1);
                    if (r != null) break;
                }
                c1 = c1.nextProbablePrime();
            }
            if (r == null) continue;

            // Choose c0 closest to c0Est with c0 == r (mod c1)
            BigInteger kStep = roundedDiv(c0Est.subtract(r), c1);
            BigInteger c0 = r.add(kStep.multiply(c1));
            if (c0.signum() <= 0 || !c0.gcd(c1).equals(ONE)) continue;

            // Exact non-monic base-(c0, c1) expansion: sum a_i c0^i c1^(4-i) = N
            BigInteger c0Inv = c0.modInverse(c1);
            BigInteger R3 = divideExact(N.subtract(a4.multiply(c0.pow(4))), c1);

            BigInteger c0Pow3 = c0.pow(3);
            BigInteger a3 = nearestCongruent(roundedDiv(R3, c0Pow3),
                    R3.multiply(c0Inv.modPow(BigInteger.valueOf(3), c1)).mod(c1), c1);
            BigInteger R2 = divideExact(R3.subtract(a3.multiply(c0Pow3)), c1);

            BigInteger c0Pow2 = c0.multiply(c0);
            BigInteger a2 = nearestCongruent(roundedDiv(R2, c0Pow2),
                    R2.multiply(c0Inv.modPow(TWO, c1)).mod(c1), c1);
            BigInteger R1 = divideExact(R2.subtract(a2.multiply(c0Pow2)), c1);

            BigInteger a1 = nearestCongruent(roundedDiv(R1, c0),
                    R1.multiply(c0Inv).mod(c1), c1);
            BigInteger a0 = divideExact(R1.subtract(a1.multiply(c0)), c1);

            BigInteger[] f = {a0, a1, a2, a3, a4};
            BigInteger[] g = {c0.negate(), c1};

            // Center-translate x -> x + t to minimize |a3|
            BigInteger tShift = roundedDiv(f[3].negate(), FOUR.multiply(f[4]));
            if (tShift.signum() != 0) {
                f = translatePoly(f, tShift);
                g = translatePoly(g, tShift);
            }

            // Quick linear rotation f <- f + (j1*x + j0)*g optimizing fast proxy
            double baseSkew = GnfsPolyScorer.optimizeSkewness(f, g);
            double bestProxy = GnfsPolyScorer.logSkewedL2Norm(f, baseSkew)
                    + GnfsPolyScorer.logSkewedL2Norm(g, baseSkew)
                    + GnfsPolyScorer.murphyAlpha(f) + GnfsPolyScorer.murphyAlpha(g);
            BigInteger[] bestF = f;

            for (int j1 = -2; j1 <= 2; j1++) {
                for (int j0 = -2; j0 <= 2; j0++) {
                    if (j1 == 0 && j0 == 0) continue;
                    BigInteger[] candF = f.clone();
                    BigInteger bj0 = BigInteger.valueOf(j0);
                    BigInteger bj1 = BigInteger.valueOf(j1);
                    candF[0] = candF[0].add(bj0.multiply(g[0]));
                    candF[1] = candF[1].add(bj0.multiply(g[1])).add(bj1.multiply(g[0]));
                    candF[2] = candF[2].add(bj1.multiply(g[1]));
                    double proxy = GnfsPolyScorer.logSkewedL2Norm(candF, baseSkew)
                            + GnfsPolyScorer.logSkewedL2Norm(g, baseSkew)
                            + GnfsPolyScorer.murphyAlpha(candF) + GnfsPolyScorer.murphyAlpha(g);
                    if (proxy < bestProxy) {
                        bestProxy = proxy;
                        bestF = candF;
                    }
                }
            }

            GnfsPolyScorer.PolyPair pair = new GnfsPolyScorer.PolyPair(
                    normalizeLeadSign(bestF), normalizeLeadSign(g));
            GnfsPolyScorer.ScoreReport rep = GnfsPolyScorer.score(pair, N, 4, 1, 1L, mp);
            if (rep.valid() && (best == null || rep.murphyE() > best.score().murphyE())) {
                best = new BaselineResult(pair, rep);
            }
        }
        return best;
    }

    // -------------------------------------------------------------------------
    // 5. Side-by-Side 256-Bit & 512-Bit Benchmark Driver
    // -------------------------------------------------------------------------
    private static void runSuite(int bits, int count, GnfsPolyScorer.MurphyParams mp) {
        BigInteger[] moduli = generateBalancedSemiprimes(bits, count, 20261215L);
        System.out.printf("%n=== %d-BIT BALANCED SEMIPRIMES (%d moduli, exact |Res|=N) ===%n", bits, count);
        System.out.println("  Idx | Method     |  alpha(f)  alpha(g) |  logL2(f)+logL2(g) |  skewness  |   Murphy E    | ms");
        System.out.println("  ----+------------+---------------------+--------------------+------------+---------------+----");

        double sumE22 = 0, sumE41 = 0, sumA22 = 0, sumA41 = 0, sumN22 = 0, sumN41 = 0;
        for (int i = 0; i < count; i++) {
            BigInteger N = moduli[i];

            long t0 = System.nanoTime();
            BaselineResult r22 = montgomeryDeg22(N, 40, mp);
            long ms22 = (System.nanoTime() - t0) / 1_000_000L;

            long t1 = System.nanoTime();
            BaselineResult r41 = kleinjungNonMonicDeg41(N, 40, mp);
            long ms41 = (System.nanoTime() - t1) / 1_000_000L;

            var s22 = r22.score();
            var s41 = r41.score();
            sumE22 += s22.murphyE(); sumE41 += s41.murphyE();
            sumA22 += s22.alphaF() + s22.alphaG(); sumA41 += s41.alphaF() + s41.alphaG();
            sumN22 += s22.logL2F() + s22.logL2G(); sumN41 += s41.logL2F() + s41.logL2G();

            System.out.printf("  #%02d | Mont (2,2) | %+8.3f  %+8.3f | %18.3f | %10.2f | %.7e | %3d%n",
                    i, s22.alphaF(), s22.alphaG(), s22.logL2F() + s22.logL2G(),
                    s22.optSkewness(), s22.murphyE(), ms22);
            System.out.printf("  #%02d | Klei (4,1) | %+8.3f  %+8.3f | %18.3f | %10.2f | %.7e | %3d%n",
                    i, s41.alphaF(), s41.alphaG(), s41.logL2F() + s41.logL2G(),
                    s41.optSkewness(), s41.murphyE(), ms41);
        }
        System.out.printf("  AVG | Mont (2,2) | alphaSum=%+7.3f | normSum=%7.3f | avgE=%.7e%n",
                sumA22 / count, sumN22 / count, sumE22 / count);
        System.out.printf("  AVG | Klei (4,1) | alphaSum=%+7.3f | normSum=%7.3f | avgE=%.7e%n",
                sumA41 / count, sumN41 / count, sumE41 / count);
    }

    public static void main(String[] args) {
        verifyGauss2DHalfTies();
        boolean full = args.length > 0 && args[0].equals("--full");
        int count = full ? 10 : 5;
        runSuite(256, count, GnfsPolyScorer.MurphyParams.BITS_256);
        runSuite(512, count, GnfsPolyScorer.MurphyParams.BITS_512);
    }
    private static void verifyGauss2DHalfTies() {
        BigInteger[][] cases = {
            {BigInteger.ONE, BigInteger.ONE, BigInteger.ZERO, BigInteger.ONE, BigInteger.ZERO, BigInteger.ONE},
            {BigInteger.TWO, BigInteger.ZERO, BigInteger.ZERO, BigInteger.ONE, BigInteger.TWO, BigInteger.ZERO}
        };
        for (BigInteger[] c : cases) {
            BigInteger[] v1 = {c[0], c[1], c[2]};
            BigInteger[] v2 = {c[3], c[4], c[5]};
            gaussReduce2D(v1, v2);
            BigInteger n1 = dot3(v1, v1), n2 = dot3(v2, v2), d12 = dot3(v1, v2);
            if (n2.compareTo(n1) < 0 || d12.abs().shiftLeft(1).compareTo(n1) > 0) {
                throw new AssertionError("gaussReduce2D half-tie invariant violated");
            }
        }
    }
}
