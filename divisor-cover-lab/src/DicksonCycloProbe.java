import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.stream.IntStream;

/**
 * DicksonCycloProbe (JDK 21+, tested on JDK 27)
 *
 * Step 3A patched audit for divisor-cover-lab/:
 *   - Self-checks: Exact symbolic factorization of monic Dickson D_6(x,1) - D_6(y,1),
 *                  6-limb modular reduction vs. BigInteger.remainder, strict positivity
 *                  min(S) > max(T), and exact product certification for factorComplete64.
 *   - EXP 1:       Univariate Cyclotomic x^k - y^k, Monic Dickson D_k(x, 1), and 2-sided
 *                  Dickson+CRT across n in {4096, 16384, 65536, 262144}, (C,c) in {(1,1),(1.5,1.5)}.
 *                  Computes exact continuous CRT cap in code and ASSERTS gain <= cap.
 *   - EXP 2:       Interleaved S, T (disjoint, |s - t| > 0) and Multivariate v = 2 covers
 *                  (Bivariate Dickson sum D_k(x1)+D_k(x2) with doubled k_max, Bivariate
 *                  product D_k(x1)*D_k(x2), and Eisenstein norm x1^{2k}-x1^k*x2^k+x2^{2k}).
 *   - EXP 3:       Umans-Wang Clause (ii) Prefactoring Smoothness Audit at n in {4096, 16384, 65536}:
 *                  exact complete factorization of realized s - t (prod == s - t asserted) measuring
 *                  P+(s - t) <= n, P+(s - t) <= sqrt(n), and median log2(P+) / log2(H).
 */
public final class DicksonCycloProbe {

    private static final BigInteger ZERO = BigInteger.ZERO;
    private static final BigInteger ONE  = BigInteger.ONE;
    private static final BigInteger TWO  = BigInteger.TWO;
    private static final int[] SMALL_PRIMES = sievePrimes(100_000);
    private static final long[] MR_BASES = {
            2L, 325L, 9375L, 28178L, 450775L, 9780504L, 1795265022L
    };

    // -------------------------------------------------------------------------
    // 1. Exact Monic Dickson D_k(x, a=1) & Allocation-Free 168-Bit Limbs
    // -------------------------------------------------------------------------
    private static BigInteger dicksonExact(BigInteger x, int k) {
        if (k == 0) return TWO;
        if (k == 1) return x;
        BigInteger prev2 = TWO;
        BigInteger prev1 = x;
        for (int i = 2; i <= k; i++) {
            BigInteger cur = x.multiply(prev1).subtract(prev2);
            prev2 = prev1;
            prev1 = cur;
        }
        return prev1;
    }

    /** Allocation-free 6-limb representation of positive integers up to 168 bits (H <= 2^{140}). */
    private static final class Limbs168 {
        private static final long MASK28 = (1L << 28) - 1L;
        private static final long POW28  = 1L << 28;
        final long l5, l4, l3, l2, l1, l0;

        Limbs168(BigInteger x) {
            if (x.signum() <= 0 || x.bitLength() > 168) {
                throw new IllegalArgumentException("Expected 1..168-bit positive int, got " + x.bitLength());
            }
            this.l0 = x.longValue() & MASK28;
            this.l1 = x.shiftRight(28).longValue() & MASK28;
            this.l2 = x.shiftRight(56).longValue() & MASK28;
            this.l3 = x.shiftRight(84).longValue() & MASK28;
            this.l4 = x.shiftRight(112).longValue() & MASK28;
            this.l5 = x.shiftRight(140).longValue() & MASK28;
        }

        int mod(int d) {
            long dm = d;
            long p28 = POW28 % dm;
            long r = l5 % dm;
            r = (r * p28 + l4) % dm;
            r = (r * p28 + l3) % dm;
            r = (r * p28 + l2) % dm;
            r = (r * p28 + l1) % dm;
            r = (r * p28 + l0) % dm;
            return (int) r;
        }
    }

    // -------------------------------------------------------------------------
    // 2. Exact Coverage Evaluator (Separated & Disjoint-Interleaved)
    // -------------------------------------------------------------------------
    private record CovMetrics(double fullCovPct, double upPrimPct, int upPrimHits, int totalUpPrimes) {}

    private static CovMetrics evaluateCoverage(
            BigInteger[] S, BigInteger[] T, int n, boolean requireStrictSeparation, boolean[] isPrime) {
        if (requireStrictSeparation) {
            BigInteger minS = S[0], maxT = T[0];
            for (BigInteger s : S) if (s.compareTo(minS) < 0) minS = s;
            for (BigInteger t : T) if (t.compareTo(maxT) > 0) maxT = t;
            if (minS.compareTo(maxT) <= 0) {
                throw new AssertionError("Strict Umans-Wang positivity violated: min(S) <= max(T)");
            }
        } else {
            Set<BigInteger> sSet = new HashSet<>(S.length * 2);
            Collections.addAll(sSet, S);
            for (BigInteger t : T) {
                if (sSet.contains(t)) throw new AssertionError("Interleaved sets S and T are not disjoint!");
            }
        }

        Limbs168[] sLimb = new Limbs168[S.length];
        Limbs168[] tLimb = new Limbs168[T.length];
        for (int i = 0; i < S.length; i++) sLimb[i] = new Limbs168(S[i]);
        for (int i = 0; i < T.length; i++) tLimb[i] = new Limbs168(T[i]);

        int halfN = n / 2;
        // Partition-invariant: disjoint [1, n] tiles are summed sequentially after parallel completion
        int chunks = Math.min(32, Math.max(4, Runtime.getRuntime().availableProcessors() * 2));
        int chunkSize = (n + chunks - 1) / chunks;

        int[][] counts = IntStream.range(0, chunks).parallel().mapToObj(ci -> {
            int dLo = Math.max(1, ci * chunkSize + 1);
            int dHi = Math.min(n, (ci + 1) * chunkSize);
            int[] stamp = new int[n + 1];
            int fullHits = 0, upHits = 0, upTot = 0;

            for (int d = dLo; d <= dHi; d++) {
                boolean isUp = (d > halfN && isPrime[d]);
                if (isUp) upTot++;
                for (Limbs168 sl : sLimb) stamp[sl.mod(d)] = d;
                boolean hit = false;
                for (Limbs168 tl : tLimb) {
                    if (stamp[tl.mod(d)] == d) { hit = true; break; }
                }
                if (hit) {
                    fullHits++;
                    if (isUp) upHits++;
                }
            }
            return new int[]{fullHits, upHits, upTot};
        }).toArray(int[][]::new);

        int fullHits = 0, upHits = 0, upTot = 0;
        for (int[] c : counts) { fullHits += c[0]; upHits += c[1]; upTot += c[2]; }

        // Spot-certify 40 random divisors against exact BigInteger subtraction & remainder
        Random chk = new Random(n * 31337L + S.length);
        for (int i = 0; i < 40; i++) {
            int d = 2 + chk.nextInt(n - 1);
            BigInteger dBig = BigInteger.valueOf(d);
            boolean fastHit = false;
            Set<Integer> sMod = new HashSet<>();
            for (Limbs168 sl : sLimb) sMod.add(sl.mod(d));
            for (Limbs168 tl : tLimb) if (sMod.contains(tl.mod(d))) { fastHit = true; break; }

            boolean exactHit = false;
            outer:
            for (BigInteger s : S) {
                for (BigInteger t : T) {
                    BigInteger diff = s.subtract(t).abs();
                    if (diff.signum() > 0 && diff.remainder(dBig).signum() == 0) { exactHit = true; break outer; }
                }
            }
            if (fastHit != exactHit) throw new AssertionError("Modular vs. BigInteger coverage mismatch at d=" + d);
        }

        return new CovMetrics(100.0 * fullHits / n, 100.0 * upHits / upTot, upHits, upTot);
    }

    // -------------------------------------------------------------------------
    // 3. Family Builders (Univariate, CRT-Steered, Interleaved, Multivariate v=2)
    // -------------------------------------------------------------------------
    private static BigInteger[][] buildUnivariateCover(
            BigInteger H, int m, int k, boolean dickson, boolean interleaved) {
        BigInteger bMax = nthRootFloor(H, k);
        if (bMax.compareTo(BigInteger.valueOf(2L * m + 4)) < 0) return null;

        BigInteger[] S = new BigInteger[m];
        BigInteger[] T = new BigInteger[m];
        if (!interleaved) {
            // Strict separation: T bases in [2, m+1], S bases in [m+2, 2m+1] (compact consecutive)
            for (int i = 0; i < m; i++) {
                BigInteger y = BigInteger.valueOf(2 + i);
                BigInteger x = BigInteger.valueOf(2 + m + i);
                T[i] = dickson ? dicksonExact(y, k) : y.pow(k);
                S[i] = dickson ? dicksonExact(x, k) : x.pow(k);
            }
        } else {
            // Interleaved disjoint bases: T = even [2, 4, ..., 2m], S = odd [3, 5, ..., 2m+1]
            for (int i = 0; i < m; i++) {
                BigInteger y = BigInteger.valueOf(2 + 2 * i);
                BigInteger x = BigInteger.valueOf(3 + 2 * i);
                T[i] = dickson ? dicksonExact(y, k) : y.pow(k);
                S[i] = dickson ? dicksonExact(x, k) : x.pow(k);
            }
        }
        for (int i = 0; i < m; i++) {
            if (S[i].compareTo(H) > 0 || T[i].compareTo(H) > 0) {
                throw new AssertionError("Cover element exceeded H!");
            }
        }
        return new BigInteger[][]{S, T};
    }

    /**
     * Two-sided CRT-steered monic Dickson D_k(x, 1) cover preserving strict separation min(S) > max(T):
     *   - T bases in [2, Bmid], S bases in [Bmid+1, Bmax] with Bmax = floor(H^{1/k}), Bmid = Bmax/2.
     *   - Steers S[1..m-1] == T[0] (mod prod p_i) and T[1..m-1] == S[0] (mod prod q_j) for distinct
     *     upper-half primes in (n/2, n] not already hit, packing as many primes per base as fit.
     */
    private static BigInteger[][] buildDicksonCrtCover(
            BigInteger H, int m, int k, int n, boolean[] isPrime) {
        BigInteger bMax = nthRootFloor(H, k);
        BigInteger bMid = bMax.shiftRight(1);
        BigInteger spanS = bMax.subtract(bMid);
        BigInteger spanT = bMid.subtract(TWO);

        List<Integer> upPrimes = new ArrayList<>();
        for (int p = (n / 2) + 1; p <= n; p++) if (isPrime[p]) upPrimes.add(p);

        BigInteger[] xBase = new BigInteger[m];
        BigInteger[] yBase = new BigInteger[m];
        yBase[0] = TWO;
        xBase[0] = bMax;

        Set<BigInteger> usedX = new HashSet<>();
        Set<BigInteger> usedY = new HashSet<>();
        usedX.add(xBase[0]);
        usedY.add(yBase[0]);

        int pCursor = 0;

        // Steer S[1..m-1] against anchor yBase[0]
        for (int i = 1; i < m; i++) {
            BigInteger mod = ONE;
            while (pCursor < upPrimes.size()) {
                BigInteger pBig = BigInteger.valueOf(upPrimes.get(pCursor));
                if (mod.multiply(pBig).compareTo(spanS) <= 0) {
                    mod = mod.multiply(pBig);
                    pCursor++;
                } else break;
            }
            BigInteger cand;
            if (mod.compareTo(ONE) > 0) {
                // Choose smallest cand > bMid with cand == yBase[0] (mod mod)
                BigInteger rem = yBase[0].mod(mod);
                BigInteger q = bMid.add(ONE).subtract(rem).add(mod).subtract(ONE).divide(mod);
                cand = rem.add(q.multiply(mod));
                while (usedX.contains(cand) && cand.add(mod).compareTo(bMax) <= 0) cand = cand.add(mod);
            } else {
                cand = bMid.add(BigInteger.valueOf(i));
            }
            long offX = 0;
            while (usedX.contains(cand) || cand.compareTo(bMax) > 0 || cand.compareTo(bMid) <= 0) {
                if (offX > 1_000_000L) throw new IllegalStateException("Dickson X fallback exhausted");
                cand = bMid.add(BigInteger.valueOf(1 + i + usedX.size() + (offX++)));
            }
            xBase[i] = cand;
            usedX.add(cand);
        }

        // Steer T[1..m-1] against anchor xBase[0]
        for (int j = 1; j < m; j++) {
            BigInteger mod = ONE;
            while (pCursor < upPrimes.size()) {
                BigInteger pBig = BigInteger.valueOf(upPrimes.get(pCursor));
                if (mod.multiply(pBig).compareTo(spanT) <= 0) {
                    mod = mod.multiply(pBig);
                    pCursor++;
                } else break;
            }
            BigInteger cand;
            if (mod.compareTo(ONE) > 0) {
                BigInteger rem = xBase[0].mod(mod);
                cand = (rem.compareTo(TWO) >= 0) ? rem : rem.add(mod);
                while (usedY.contains(cand) && cand.add(mod).compareTo(bMid) <= 0) cand = cand.add(mod);
            } else {
                cand = BigInteger.valueOf(2 + j);
            }
            long offY = 0;
            while (usedY.contains(cand) || cand.compareTo(bMid) > 0 || cand.compareTo(TWO) < 0) {
                if (offY > 1_000_000L) throw new IllegalStateException("Dickson Y fallback exhausted");
                cand = BigInteger.valueOf(2 + j + usedY.size() + (offY++));
            }
            yBase[j] = cand;
            usedY.add(cand);
        }

        BigInteger[] S = new BigInteger[m];
        BigInteger[] T = new BigInteger[m];
        for (int i = 0; i < m; i++) {
            S[i] = dicksonExact(xBase[i], k);
            T[i] = dicksonExact(yBase[i], k);
            if (S[i].compareTo(H) > 0 || T[i].compareTo(H) > 0) {
                throw new AssertionError("Dickson+CRT exceeded H!");
            }
        }
        return new BigInteger[][]{S, T};
    }

    /**
     * Bivariate v = 2 covers using a compact sqrt(m) x sqrt(m) grid (doubling k_max vs. 1D):
     *   mode 0: Bivariate Dickson Sum    D_k(x1,1) + D_k(x2,1)
     *   mode 1: Bivariate Dickson Prod   D_k(x1,1) * D_k(x2,1)
     *   mode 2: Bivariate Eisenstein     x1^{2k} - x1^k * x2^k + x2^{2k}
     */
    private static BigInteger[][] buildBivariateCover(BigInteger H, int m, int k, int mode) {
        int g = Math.max(2, (int) Math.ceil(Math.sqrt(m)));
        BigInteger[] T = new BigInteger[m];
        BigInteger[] S = new BigInteger[m];

        // Pack T in low grid [2..g+1]^2 and S in high grid [g+2..2g+1]^2
        int idx = 0;
        for (int a = 0; a < g && idx < m; a++) {
            for (int b = 0; b < g && idx < m; b++) {
                BigInteger y1 = BigInteger.valueOf(2 + a);
                BigInteger y2 = BigInteger.valueOf(2 + b);
                BigInteger x1 = BigInteger.valueOf(2 + g + a);
                BigInteger x2 = BigInteger.valueOf(2 + g + b);
                if (mode == 0) {
                    T[idx] = dicksonExact(y1, k).add(dicksonExact(y2, k));
                    S[idx] = dicksonExact(x1, k).add(dicksonExact(x2, k));
                } else if (mode == 1) {
                    T[idx] = dicksonExact(y1, k).multiply(dicksonExact(y2, k));
                    S[idx] = dicksonExact(x1, k).multiply(dicksonExact(x2, k));
                } else {
                    BigInteger y1k = y1.pow(k), y2k = y2.pow(k);
                    BigInteger x1k = x1.pow(k), x2k = x2.pow(k);
                    T[idx] = y1k.multiply(y1k).subtract(y1k.multiply(y2k)).add(y2k.multiply(y2k));
                    S[idx] = x1k.multiply(x1k).subtract(x1k.multiply(x2k)).add(x2k.multiply(x2k));
                }
                if (S[idx].compareTo(H) > 0 || T[idx].compareTo(H) > 0) return null;
                idx++;
            }
        }
        return new BigInteger[][]{S, T};
    }

    private static BigInteger[][] buildRandomSeparatedCover(BigInteger H, int m, Random rng) {
        BigInteger halfH = H.shiftRight(1);
        BigInteger[] T = new BigInteger[m];
        BigInteger[] S = new BigInteger[m];
        Set<BigInteger> used = new HashSet<>();
        for (int i = 0; i < m; i++) {
            BigInteger t;
            do { t = new BigInteger(halfH.bitLength(), rng).mod(halfH.subtract(ONE)).add(ONE); }
            while (!used.add(t));
            T[i] = t;

            BigInteger s;
            do { s = halfH.add(ONE).add(new BigInteger(halfH.bitLength(), rng).mod(H.subtract(halfH))); }
            while (!used.add(s) || s.compareTo(H) > 0);
            S[i] = s;
        }
        return new BigInteger[][]{S, T};
    }

    // -------------------------------------------------------------------------
    // 4. EXP 1: Univariate Cyclotomic, Monic Dickson D_k(x,1) & Certified CRT Cap
    // -------------------------------------------------------------------------
    /** Returns exact integer cube root when n is a perfect cube (eliminating 1-ulp Math.cbrt drift). */
    private static double exactCubeOrCbrt(int n) {
        int r = (int) Math.round(Math.cbrt(n));
        while ((long) r * r * r > n) r--;
        while ((long) (r + 1) * (r + 1) * (r + 1) <= n) r++;
        return ((long) r * r * r == n) ? (double) r : Math.cbrt(n);
    }

    private static void runExp1UnivariateAndCrtCap() {
        System.out.println("=== EXP 1: Univariate x^k - y^k, Monic Dickson D_k(x, 1), & Numerical Continuous CRT-Cap Check ===");
        System.out.println("  (Numerical finite-grid CRT cap = 2*m*ln(H^{1/k}) / (ln(n/2) * (pi(n)-pi(n/2))); checks ObsGain <= Cap)\n");
        System.out.println("  n      | (C,c) |  m | k | x^k Full / UpPr | D_k Full / UpPr | D_k+CRT Full / UpPr | ObsGain | NumCap   | Check");
        System.out.println("  -------+-------+----+---+-----------------+-----------------+---------------------+---------+----------+-------");

        int[] ns = {4096, 16384, 65536, 262144};
        double[][] params = {{1.0, 1.0}, {1.5, 1.5}};
        boolean[] isPrime = sieveBool(262_144);

        for (int n : ns) {
            double n13 = exactCubeOrCbrt(n);
            for (double[] pc : params) {
                double C = pc[0], c = pc[1];
                int m = (int) Math.floor(C * n13);
                double lnH = c * n13;
                BigInteger H = expFloorBig(lnH);

                // Pick highest even k fitting separated consecutive bases [2 .. 2m+1] <= H^{1/k}
                int kMax = Math.max(2, (int) Math.floor(lnH / Math.log(2.0 * m + 2.0)));
                int kEven = (kMax >= 2) ? (kMax & ~1) : 2;
                if (BigInteger.valueOf(2L * m + 2L).pow(kEven).compareTo(H) > 0 && kEven > 2) kEven -= 2;

                BigInteger[][] cyc = buildUnivariateCover(H, m, kEven, false, false);
                BigInteger[][] dck = buildUnivariateCover(H, m, kEven, true,  false);
                BigInteger[][] crt = buildDicksonCrtCover(H, m, kEven, n, isPrime);

                CovMetrics mCyc = evaluateCoverage(cyc[0], cyc[1], n, true, isPrime);
                CovMetrics mDck = evaluateCoverage(dck[0], dck[1], n, true, isPrime);
                CovMetrics mCrt = evaluateCoverage(crt[0], crt[1], n, true, isPrime);

                double obsGainPct = mCrt.upPrimPct() - mDck.upPrimPct();
                // Exact continuous 2-sided information-theoretic upper-prime CRT steering ceiling
                double capPrimes = (2.0 * m * (lnH / kEven)) / Math.log(n / 2.0);
                double exactCapPct = 100.0 * capPrimes / mDck.totalUpPrimes();
                if (obsGainPct > exactCapPct + 1e-6) {
                    throw new AssertionError(String.format("CRT cap violated at n=%d k=%d: obs=%.2f%% > cap=%.2f%%",
                            n, kEven, obsGainPct, exactCapPct));
                }

                System.out.printf("  %6d | (%.1f) | %2d | %d | %5.2f%% / %5.2f%% | %5.2f%% / %5.2f%% |   %5.2f%% / %5.2f%%   | %+6.2f%% |  +%5.2f%% | [CAP-OK]%n",
                        n, C, m, kEven,
                        mCyc.fullCovPct(), mCyc.upPrimPct(),
                        mDck.fullCovPct(), mDck.upPrimPct(),
                        mCrt.fullCovPct(), mCrt.upPrimPct(),
                        obsGainPct, exactCapPct);
                System.out.flush();
            }
        }
    }

    // -------------------------------------------------------------------------
    // 5. EXP 2: Interleaved & Multivariate v = 2 Divisor-Cover Escape Audit
    // -------------------------------------------------------------------------
    private static void runExp2InterleavedAndMultivariate() {
        System.out.println("\n=== EXP 2: Interleaved & Multivariate v = 2 Divisor Covers (C = c = 1.0) ===");
        System.out.println("  (Tests whether disjoint interleaving or 2D grid packing escapes the univariate O(1/ln n) squeeze)\n");
        System.out.println("  n      | m  | 1D D_k (Sep) | 1D D_k (Int) | Int/Sep | 2D Sum D_k (k2) | 2D Prod D_k (k) | 2D Eisenstein (k)");
        System.out.println("  -------+----+--------------+--------------+---------+-----------------+-----------------+------------------");

        boolean[] isPrime = sieveBool(262_144);
        for (int n : new int[]{4096, 16384, 65536, 262144}) {
            double n13 = exactCubeOrCbrt(n);
            int m = (int) Math.floor(n13);
            BigInteger H = expFloorBig(n13);

            int k1 = Math.max(2, ((int) Math.floor(n13 / Math.log(2.0 * m + 2.0))) & ~1);
            if (BigInteger.valueOf(2L * m + 2L).pow(k1).compareTo(H) > 0 && k1 > 2) k1 -= 2;

            CovMetrics sep1D = evaluateCoverage(
                    buildUnivariateCover(H, m, k1, true, false)[0],
                    buildUnivariateCover(H, m, k1, true, false)[1], n, true, isPrime);
            BigInteger[][] int1DCov = buildUnivariateCover(H, m, k1, true, true);
            CovMetrics int1D = evaluateCoverage(int1DCov[0], int1DCov[1], n, false, isPrime);

            // Best feasible degree for each 2D family inside H
            int bestKSum = 1;
            BigInteger[][] covSum = null;
            for (int k = 1; k <= 24; k++) {
                BigInteger[][] cand = buildBivariateCover(H, m, k, 0);
                if (cand != null) { bestKSum = k; covSum = cand; }
            }
            CovMetrics mSum = evaluateCoverage(covSum[0], covSum[1], n, true, isPrime);

            int bestKProd = 1;
            BigInteger[][] covProd = null;
            for (int k = 1; k <= 16; k++) {
                BigInteger[][] cand = buildBivariateCover(H, m, k, 1);
                if (cand != null) { bestKProd = k; covProd = cand; }
            }
            CovMetrics mProd = evaluateCoverage(covProd[0], covProd[1], n, true, isPrime);

            int bestKEis = 1;
            BigInteger[][] covEis = null;
            for (int k = 1; k <= 16; k++) {
                BigInteger[][] cand = buildBivariateCover(H, m, k, 2);
                if (cand != null) { bestKEis = k; covEis = cand; }
            }
            CovMetrics mEis = evaluateCoverage(covEis[0], covEis[1], n, true, isPrime);

            System.out.printf("  %6d | %2d |   %5.2f%%     |   %5.2f%%     |  %.2fx  |  %5.2f%% (k=%2d)  |  %5.2f%% (k=%2d)  |   %5.2f%% (k=%2d)%n",
                    n, m,
                    sep1D.upPrimPct(), int1D.upPrimPct(), int1D.upPrimPct() / Math.max(1e-9, sep1D.upPrimPct()),
                    mSum.upPrimPct(), bestKSum,
                    mProd.upPrimPct(), bestKProd,
                    mEis.upPrimPct(), bestKEis);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 6. EXP 3: Umans-Wang Clause (ii) Prefactoring Smoothness Audit
    // -------------------------------------------------------------------------
    private static void auditSmoothnessFamily(
            String label, BigInteger[][] cov, int n, BigInteger H, int maxSamples, Random rng) {
        BigInteger[] S = cov[0], T = cov[1];
        int m = S.length;
        int totalPairs = m * m;
        boolean exhaustive = (totalPairs <= 4096);
        int step = exhaustive ? 1 : Math.max(1, totalPairs / maxSamples);

        int tested = 0, smoothN = 0, smoothSqrtN = 0;
        int sqrtN = (int) Math.floor(Math.sqrt(n));
        double log2H = logBig(H) / Math.log(2.0);
        double[] pPlusFrac = new double[exhaustive ? totalPairs : Math.min(totalPairs, maxSamples + 64)];

        int pairIdx = 0;
        for (int i = 0; i < m; i++) {
            for (int j = 0; j < m; j++) {
                if (!exhaustive && (pairIdx++ % step != 0)) continue;
                long diff = S[i].subtract(T[j]).abs().longValueExact();
                if (diff <= 1L) continue;
                long pMax = largestPrimeFactorCertified64(diff, rng);
                if (pMax <= n) smoothN++;
                if (pMax <= sqrtN) smoothSqrtN++;
                if (tested < pPlusFrac.length) {
                    pPlusFrac[tested] = (Math.log(pMax) / Math.log(2.0)) / log2H;
                }
                tested++;
            }
        }
        Arrays.sort(pPlusFrac, 0, Math.min(tested, pPlusFrac.length));
        double medFrac = pPlusFrac[Math.min(tested, pPlusFrac.length) / 2];
        System.out.printf("  %6d | %-19s | %4d |  %6.2f%%  |   %6.2f%%   |     %.3f * log2(H)%n",
                n, label, tested, 100.0 * smoothN / tested, 100.0 * smoothSqrtN / tested, medFrac);
        System.out.flush();
    }

    private static void runExp3PrefactoringSmoothness() {
        System.out.println("\n=== EXP 3: Umans-Wang Clause (ii) Prefactoring Smoothness Audit (C = c = 1.0, Exhaustive All m^2 Pairs, n <= 65,536) ===");
        System.out.println("  (Certifies prod(factors) == |s-t| on every sample; measures P+(s-t) <= n and <= sqrt(n))\n");
        System.out.println("       n | Family              | Samp | P+ <= n   | P+ <= n^1/2 | Median log2(P+) / log2(H)");
        System.out.println("  -------+---------------------+------+-----------+-------------+--------------------------");

        Random rng = new Random(20261217L);
        for (int n : new int[]{4096, 16384, 65536}) {
            double n13 = exactCubeOrCbrt(n);
            int m = (int) Math.floor(n13);
            BigInteger H = expFloorBig(n13);
            int k1 = Math.max(2, ((int) Math.floor(n13 / Math.log(2.0 * m + 2.0))) & ~1);
            if (BigInteger.valueOf(2L * m + 2L).pow(k1).compareTo(H) > 0 && k1 > 2) k1 -= 2;

            int k2 = 1;
            BigInteger[][] bivSum = null;
            for (int k = 1; k <= 24; k++) {
                BigInteger[][] cand = buildBivariateCover(H, m, k, 0);
                if (cand != null) { k2 = k; bivSum = cand; }
            }

            auditSmoothnessFamily("Random S-T",              buildRandomSeparatedCover(H, m, rng), n, H, 600, rng);
            auditSmoothnessFamily("2D Sum D_" + k2 + "(x1+x2)", bivSum,                            n, H, 600, rng);
            auditSmoothnessFamily("1D Cyc x^" + k1 + "-y^" + k1, buildUnivariateCover(H, m, k1, false, false), n, H, 600, rng);
            auditSmoothnessFamily("1D Dickson D_" + k1 + "(x,1)", buildUnivariateCover(H, m, k1, true, false),  n, H, 600, rng);
            System.out.println("  -------+---------------------+------+-----------+-------------+--------------------------");
        }
    }

    // -------------------------------------------------------------------------
    // 7. Certified 64-Bit Factorization & Self-Checks
    // -------------------------------------------------------------------------
    private static long largestPrimeFactorCertified64(long nIn, Random rng) {
        long n = nIn;
        long maxP = 1L;
        long prod = 1L;
        while ((n & 1L) == 0L) { n >>>= 1; prod <<= 1; maxP = 2L; }
        for (int i = 1; i < 64; i++) {
            int p = SMALL_PRIMES[i];
            if ((long) p * p > n) break;
            while (n % p == 0L) { n /= p; prod *= p; if (p > maxP) maxP = p; }
        }
        if (n > 1L) {
            List<Long> remFacs = new ArrayList<>();
            factorRec64(n, rng, remFacs);
            for (long f : remFacs) {
                if (!isPrime64(f)) throw new AssertionError("Non-prime factor returned: " + f);
                prod *= f;
                if (f > maxP) maxP = f;
            }
        }
        if (prod != nIn) throw new AssertionError("Exact factorization product check failed!");
        return maxP;
    }

    private static void factorRec64(long n, Random rng, List<Long> out) {
        if (n <= 1L) return;
        if (isPrime64(n)) { out.add(n); return; }
        long d = brentRho64(n, rng);
        factorRec64(d, rng, out);
        factorRec64(n / d, rng, out);
    }

    private static long addModSafe(long a, long b, long mod) {
        long d = mod - b;
        return (a >= d) ? (a - d) : (a + b);
    }

    private static long mulModSafe(long a, long b, long mod) {
        if (mod <= 3_000_000_000L) return ((a % mod) * (b % mod)) % mod;
        return BigInteger.valueOf(a).multiply(BigInteger.valueOf(b)).remainder(BigInteger.valueOf(mod)).longValue();
    }

    private static long powModSafe(long base, long exp, long mod) {
        long res = 1L, cur = base % mod, e = exp;
        while (e > 0L) {
            if ((e & 1L) == 1L) res = mulModSafe(res, cur, mod);
            cur = mulModSafe(cur, cur, mod);
            e >>>= 1;
        }
        return res;
    }

    private static boolean isPrime64(long n) {
        if (n < 2L) return false;
        for (int p : new int[]{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
            if (n == p) return true;
            if (n % p == 0L) return false;
        }
        long d = n - 1L;
        int s = Long.numberOfTrailingZeros(d);
        d >>>= s;
        for (long a : MR_BASES) {
            if (a % n == 0L) continue;
            long x = powModSafe(a, d, n);
            if (x == 1L || x == n - 1L) continue;
            boolean comp = true;
            for (int r = 1; r < s; r++) {
                x = mulModSafe(x, x, n);
                if (x == n - 1L) { comp = false; break; }
            }
            if (comp) return false;
        }
        return true;
    }

    private static long brentRho64(long n, Random rng) {
        if ((n & 1L) == 0L) return 2L;
        for (int attempt = 0; attempt < 64; attempt++) {
            long y = 1L + Long.remainderUnsigned(rng.nextLong(), n - 1L);
            long c = 1L + Long.remainderUnsigned(rng.nextLong(), n - 1L);
            long g = 1L, r = 1L, q = 1L, x = y, ys = y;
            while (g == 1L && r < (1L << 24)) {
                x = y;
                for (long i = 0; i < r; i++) y = addModSafe(mulModSafe(y, y, n), c, n);
                long k = 0;
                while (k < r && g == 1L) {
                    ys = y;
                    long lim = Math.min(64L, r - k);
                    for (long i = 0; i < lim; i++) {
                        y = addModSafe(mulModSafe(y, y, n), c, n);
                        long diff = (x >= y) ? (x - y) : (y - x);
                        if (diff == 0L) { q = 0L; break; }
                        q = mulModSafe(q, diff, n);
                    }
                    g = gcdLong(q, n);
                    k += 64L;
                }
                r <<= 1;
            }
            if (g == n) {
                do {
                    ys = addModSafe(mulModSafe(ys, ys, n), c, n);
                    long diff = (x >= ys) ? (x - ys) : (ys - x);
                    g = gcdLong(diff, n);
                } while (g == 1L);
            }
            if (g > 1L && g < n) return g;
        }
        for (long d = 3L; d * d <= n; d += 2L) if (n % d == 0L) return d;
        return n;
    }

    private static void runSelfChecks() {
        // 1. Symbolic factorization of D_6(x, 1) - D_6(y, 1) = (x-y)(x+y)((x^2+y^2-3)^2 - x^2 y^2)
        for (int x = 3; x <= 25; x++) {
            for (int y = 2; y < x; y++) {
                BigInteger bx = BigInteger.valueOf(x), by = BigInteger.valueOf(y);
                BigInteger lhs = dicksonExact(bx, 6).subtract(dicksonExact(by, 6));
                BigInteger x2 = bx.multiply(bx), y2 = by.multiply(by);
                BigInteger quad = x2.add(y2).subtract(BigInteger.valueOf(3));
                BigInteger rhs = bx.subtract(by).multiply(bx.add(by))
                        .multiply(quad.multiply(quad).subtract(x2.multiply(y2)));
                if (!lhs.equals(rhs)) throw new AssertionError("D_6 symbolic identity failed!");
            }
        }
        // 2. 6-limb reduction check vs. BigInteger.remainder
        Random rng = new Random(42L);
        for (int i = 0; i < 200; i++) {
            BigInteger v = new BigInteger(140, rng).setBit(139);
            Limbs168 lb = new Limbs168(v);
            int d = 2 + rng.nextInt(262_140);
            if (lb.mod(d) != v.remainder(BigInteger.valueOf(d)).intValueExact()) {
                throw new AssertionError("Limbs168 mod mismatch!");
            }
        }
        // 3. Certified 64-bit factorization check
        if (largestPrimeFactorCertified64(10007L * 10009L, rng) != 10009L) {
            throw new AssertionError("Factorization check failed!");
        }
        System.out.println("Self-checks: Symbolic D_6(x,1)-D_6(y,1), Limbs168 mod, & certified 64-bit factoring [PASS]\n");
        System.out.flush();
    }

    // -------------------------------------------------------------------------
    // 8. Utilities
    // -------------------------------------------------------------------------
    private static BigInteger expFloorBig(double x) {
        double log2Val = x / Math.log(2.0);
        int shift = Math.max(0, (int) Math.floor(log2Val) - 50);
        double mant = Math.pow(2.0, log2Val - shift);
        return BigInteger.valueOf(Math.max(1L, (long) Math.floor(mant))).shiftLeft(shift);
    }

    private static BigInteger nthRootFloor(BigInteger n, int k) {
        if (k == 1) return n;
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

    private static double logBig(BigInteger x) {
        int sh = Math.max(0, x.bitLength() - 53);
        return Math.log(x.shiftRight(sh).doubleValue()) + sh * Math.log(2.0);
    }

    private static long gcdLong(long a, long b) {
        while (b != 0L) { long t = a % b; a = b; b = t; }
        return a;
    }

    private static boolean[] sieveBool(int limit) {
        boolean[] isP = new boolean[limit + 1];
        Arrays.fill(isP, true);
        isP[0] = false; isP[1] = false;
        for (int i = 2; (long) i * i <= limit; i++) {
            if (isP[i]) for (int j = i * i; j <= limit; j += i) isP[j] = false;
        }
        return isP;
    }

    private static int[] sievePrimes(int limit) {
        boolean[] isP = sieveBool(limit);
        int cnt = 0;
        for (int i = 2; i <= limit; i++) if (isP[i]) cnt++;
        int[] p = new int[cnt];
        int idx = 0;
        for (int i = 2; i <= limit; i++) if (isP[i]) p[idx++] = i;
        return p;
    }

    public static void main(String[] args) {
        runSelfChecks();
        runExp1UnivariateAndCrtCap();
        runExp2InterleavedAndMultivariate();
        runExp3PrefactoringSmoothness();
    }
}
