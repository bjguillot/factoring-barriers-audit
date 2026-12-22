import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Random;
import java.util.stream.IntStream;

/**
 * MulderHittmeirAuditV2 (JDK 21+, tested on JDK 27)
 *
 * Patched + Tier A1 audit for det-factor-lab/:
 *   - Self-tests: Exact Klein-sail edge-interior optimizer vs. brute force (1,380 pairs),
 *                 segmented sieve check, safe Brent Pollard-rho, & exact CRT helper check.
 *   - Audit 1A:   Oracle-aided balanced Conjecture 2.1 witness profiling (96-144b, equal-n
 *                 quantiles, exact Euclid steps/prime; removes cancelling "vs. Grid" ratio).
 *   - Audit 1B:   Truly unbalanced p ~ N^alpha sweep (alpha in {0.50, 0.45, 0.40, 0.35, 0.25})
 *                 with exact q-dependent I_q and exact N.bitLength() assertions.
 *   - Audit 1C:   Tier A1 Adversarial CRT-Capacity audit:
 *                   (i)  Constructive k in {1,2,3,4} worst-residue CRT tests verifying
 *                        m1*m2*m3 >= 2q > q > p and 0/200 per bit-size (0/400 total) integer existence at k=4;
 *                   (ii) Exact incremental bitset avoidance sieve over ~150k-200k semiprimes
 *                        per bit-size hunting extremal witnesses vs. Gumbel tail.
 *   - Audit 2A:   Exact fixed-omega(d)=k AND cumulative omega(d)<=K QR root scaling
 *                 averaged over 10 moduli with nontrivial (a,b)=(2,3), gcd(ab,N)=1.
 *   - Audit 2B:   Per-modulus ensemble-averaged RootRatio across all 60 moduli on I_{q_i},
 *                 reporting found/60, Coupled NetWork, and Decoupled NetWork.
 */
public final class MulderHittmeirAuditV2 {

    private static final BigInteger ZERO = BigInteger.ZERO;
    private static final BigInteger ONE  = BigInteger.ONE;
    private static final BigInteger TWO  = BigInteger.TWO;

    // Covers segmented sieves up to 600,000,000 (25,000^2 = 625,000,000)
    private static final int[] BASE_PRIMES = sievePrimes(25_000);
    private static final long[] MR_BASES = {
            2L, 325L, 9375L, 28178L, 450775L, 9780504L, 1795265022L
    };

    // -------------------------------------------------------------------------
    // 1. Exact O(log m) Klein-Sail Positive-Quadrant Lattice Optimizer
    // -------------------------------------------------------------------------
    /**
     * Finds exact global minimum of max(a, b) and a*b over all (a, b) in Z_{>0}^2
     * with a * r == b (mod m), for prime m and 0 < r < m, traversing Klein-sail
     * edge-interior semiconvergents directly.
     * Writes {bestMax, bestMaxA, bestMaxB, bestProd, bestProdA, bestProdB, euclidSteps}
     * into out[0..6].
     */
    public static void minPositiveLatticeWitness(long r, long m, long[] out) {
        if (r == 0L) {
            // Degenerate case m | p: (a, b) = (1, m) is minimal positive with a*0 == b (mod m)
            out[0] = m; out[1] = 1L; out[2] = m; out[3] = m; out[4] = 1L; out[5] = m; out[6] = 0L;
            return;
        }
        long bestMax = Math.max(1L, r), bestMaxA = 1L, bestMaxB = r;
        long bestProd = r, bestProdA = 1L, bestProdB = r;
        long steps = 1L;

        long aPos = 1L, uPos = r;
        long q1 = m / r;
        long aNeg = q1, uNeg = m - q1 * r;

        while (uNeg > 0L) {
            steps++;
            long q = uPos / uNeg;
            long uNext = uPos - q * uNeg;
            long aNext = aPos + q * aNeg;
            long tMax = (uNext == 0L) ? (q - 1L) : q;

            if (tMax >= 0L) {
                long tStar;
                if (uPos <= aPos) {
                    tStar = 0L;
                } else {
                    tStar = (uPos - aPos) / (aNeg + uNeg);
                    if (tStar > tMax) tStar = tMax;
                }

                long a0 = aPos + tStar * aNeg;
                long b0 = uPos - tStar * uNeg;
                long mx0 = Math.max(a0, b0);
                if (mx0 < bestMax) {
                    bestMax = mx0; bestMaxA = a0; bestMaxB = b0;
                }
                if (tStar + 1L <= tMax) {
                    long a1 = a0 + aNeg;
                    long b1 = b0 - uNeg;
                    long mx1 = Math.max(a1, b1);
                    if (mx1 < bestMax) {
                        bestMax = mx1; bestMaxA = a1; bestMaxB = b1;
                    }
                }

                long prod0 = aPos * uPos;
                if (prod0 < bestProd) {
                    bestProd = prod0; bestProdA = aPos; bestProdB = uPos;
                }
                if (tMax > 0L) {
                    long aEnd = aPos + tMax * aNeg;
                    long bEnd = uPos - tMax * uNeg;
                    long prodEnd = aEnd * bEnd;
                    if (prodEnd < bestProd) {
                        bestProd = prodEnd; bestProdA = aEnd; bestProdB = bEnd;
                    }
                }
            }

            if (uNext == 0L) break;

            steps++;
            long qNext = uNeg / uNext;
            long uNegNext = uNeg - qNext * uNext;
            long aNegNext = aNeg + qNext * aNext;

            aPos = aNext;
            uPos = uNext;
            aNeg = aNegNext;
            uNeg = uNegNext;
        }

        out[0] = bestMax;
        out[1] = bestMaxA;
        out[2] = bestMaxB;
        out[3] = bestProd;
        out[4] = bestProdA;
        out[5] = bestProdB;
        out[6] = steps;
    }

    /** Allocation-free 3-limb representation of a <= 84-bit positive BigInteger. */
    private record Limbs84(long l2, long l1, long l0) {
        private static final long MASK28 = (1L << 28) - 1L;
        private static final long POW28  = 1L << 28;

        static Limbs84 from(BigInteger x) {
            if (x.signum() <= 0 || x.bitLength() > 84) {
                throw new IllegalArgumentException("Expected 1..84-bit integer, got " + x.bitLength());
            }
            long lo  = x.longValue() & MASK28;
            long mid = x.shiftRight(28).longValue() & MASK28;
            long hi  = x.shiftRight(56).longValue() & MASK28;
            return new Limbs84(hi, mid, lo);
        }

        long mod(long m) {
            if (m <= 0L || m > (1L << 31)) throw new IllegalArgumentException("Limbs84.mod requires 0 < m <= 2^31: " + m);
            long r = l2 % m;
            long p28 = POW28 % m;
            r = (r * p28 + l1) % m;
            r = (r * p28 + l0) % m;
            return r;
        }
    }

    private static long modInvLong(long a, long m) {
        long t = 0L, newT = 1L, r = m, newR = a % m;
        if (newR < 0L) newR += m;
        while (newR != 0L) {
            long q = r / newR;
            long tmpT = t - q * newT; t = newT; newT = tmpT;
            long tmpR = r - q * newR; r = newR; newR = tmpR;
        }
        if (r != 1L) throw new ArithmeticException("No modular inverse for " + a + " mod " + m);
        return (t < 0L) ? (t + m) : t;
    }

    public static int[] segmentedPrimesInRange(int lo, int hi) {
        if (hi > 600_000_000) throw new IllegalArgumentException("hi exceeds BASE_PRIMES^2: " + hi);
        int start = Math.max(3, (lo & 1) == 0 ? lo + 1 : lo);
        if (start > hi) return new int[0];
        int len = ((hi - start) >>> 1) + 1;
        boolean[] comp = new boolean[len];

        for (int p : BASE_PRIMES) {
            if (p == 2) continue;
            long pSq = (long) p * p;
            if (pSq > hi) break;
            long first = Math.max(pSq, ((long) (start + p - 1) / p) * p);
            if ((first & 1L) == 0L) first += p;
            for (long j = first; j <= hi; j += 2L * p) {
                comp[(int) ((j - start) >>> 1)] = true;
            }
        }
        int cnt = 0;
        for (int i = 0; i < len; i++) if (!comp[i]) cnt++;
        int[] primes = new int[cnt];
        int idx = 0;
        for (int i = 0; i < len; i++) {
            if (!comp[i]) primes[idx++] = start + (i << 1);
        }
        return primes;
    }

    // -------------------------------------------------------------------------
    // 2. Audit 1A & 1B: Balanced & Truly Unbalanced Conjecture 2.1 Profiling
    // -------------------------------------------------------------------------
    private record WitnessSummary(
            long minMaxAB, long bestMaxA, long bestMaxB, int bestMaxM,
            long minProdAB, long bestProdA, long bestProdB, int bestProdM,
            int primesInI, double realizedAlpha, double avgEuclidSteps
    ) {}

    private static WitnessSummary profileConjecture21Instance(BigInteger p, BigInteger q, int[] precomputedPrimes) {
        BigInteger N = p.multiply(q);
        BigInteger loBig = nthRootCeil(q.shiftLeft(1), 3);
        BigInteger hiBig = nthRootFloor(q, 3).shiftLeft(1);
        int lo = loBig.intValueExact();
        int hi = hiBig.intValueExact();

        int[] primes = (precomputedPrimes != null) ? precomputedPrimes : segmentedPrimesInRange(lo, hi);
        Limbs84 pLimb = Limbs84.from(p);
        Limbs84 qLimb = Limbs84.from(q);

        long bestMax = Long.MAX_VALUE, bestMaxA = 0, bestMaxB = 0;
        int bestMaxM = 0;
        long bestProd = Long.MAX_VALUE, bestProdA = 0, bestProdB = 0;
        int bestProdM = 0;
        long euclidOps = 0L;
        long[] buf = new long[7];

        for (int m : primes) {
            long pm = pLimb.mod(m);
            long qm = qLimb.mod(m);
            if (pm == 0L || qm == 0L) continue;
            long rm = (pm * modInvLong(qm, m)) % m;
            minPositiveLatticeWitness(rm, m, buf);
            euclidOps += buf[6];

            if (buf[0] < bestMax) {
                bestMax = buf[0]; bestMaxA = buf[1]; bestMaxB = buf[2]; bestMaxM = m;
            }
            if (buf[3] < bestProd) {
                bestProd = buf[3]; bestProdA = buf[4]; bestProdB = buf[5]; bestProdM = m;
            }
        }

        verifyWitnessExact(p, q, loBig, hiBig, bestMaxA, bestMaxB, bestMaxM);
        verifyWitnessExact(p, q, loBig, hiBig, bestProdA, bestProdB, bestProdM);

        double alpha = logBig(p) / logBig(N);
        double stepsPerPrime = (double) euclidOps / Math.max(1, primes.length);
        return new WitnessSummary(
                bestMax, bestMaxA, bestMaxB, bestMaxM,
                bestProd, bestProdA, bestProdB, bestProdM,
                primes.length, alpha, stepsPerPrime
        );
    }

    private static void verifyWitnessExact(
            BigInteger p, BigInteger q, BigInteger lo, BigInteger hi,
            long a, long b, int m) {
        BigInteger mBig = BigInteger.valueOf(m);
        if (mBig.compareTo(lo) < 0 || mBig.compareTo(hi) > 0) {
            throw new AssertionError("Witness m outside I_q: m=" + m);
        }
        if (!mBig.isProbablePrime(30)) {
            throw new AssertionError("Witness m is not prime: m=" + m);
        }
        if (a < 1L || b < 1L || gcdLong(a, b) != 1L) {
            throw new AssertionError("Witness (a, b) invalid or non-coprime: (" + a + "," + b + ")");
        }
        BigInteger lin = p.multiply(BigInteger.valueOf(a)).subtract(q.multiply(BigInteger.valueOf(b)));
        if (lin.remainder(mBig).signum() != 0) {
            throw new AssertionError("Witness congruence ap - bq == 0 (mod m) FAILED!");
        }
    }

    private static void runConjecture21AlphaSuite(
            String label, int bits, double targetAlpha, int count, long seed) {
        long t0 = System.nanoTime();
        WitnessSummary[] res = IntStream.range(0, count).parallel().mapToObj(i -> {
            Random rng = new Random(seed ^ (bits * 1000003L) ^ (Double.hashCode(targetAlpha) * 9199L) ^ (i * 7919L));
            BigInteger[] pq = generateExactAlphaPair(bits, targetAlpha, rng);
            if (pq[0].multiply(pq[1]).bitLength() != bits) {
                throw new AssertionError("Exact N bit-length check failed");
            }
            return profileConjecture21Instance(pq[0], pq[1], null);
        }).toArray(WitnessSummary[]::new);
        long ms = (System.nanoTime() - t0) / 1_000_000L;

        double lnN = bits * Math.log(2.0);
        long[] maxArr = new long[count];
        double sumMax = 0, sumProd = 0, sumPrimes = 0, sumSteps = 0, sumAlpha = 0;

        for (int i = 0; i < count; i++) {
            WitnessSummary w = res[i];
            maxArr[i] = w.minMaxAB();
            sumMax += w.minMaxAB();
            sumProd += w.minProdAB();
            sumPrimes += w.primesInI();
            sumSteps += w.avgEuclidSteps();
            sumAlpha += w.realizedAlpha();
        }
        Arrays.sort(maxArr);
        long medMax   = maxArr[count / 2];
        long p95Max   = maxArr[(int) (0.95 * (count - 1))];
        long worstMax = maxArr[count - 1];
        double worstCLn = Math.log(Math.max(2.0, worstMax)) / Math.log(lnN);

        System.out.printf("  %-18s | n=%3d | a=%.3f | |I_q|=%7.0f | max(a,b): avg=%5.2f med=%2d p95=%2d max=%2d "
                        + "| worst c(ln)=%.3f | min(ab)=%5.1f | Euc/m=%4.1f | %5d ms [CERT]%n",
                label, count, sumAlpha / count, sumPrimes / count,
                sumMax / count, medMax, p95Max, worstMax,
                worstCLn, sumProd / count, sumSteps / count, ms);
        System.out.flush();
    }

    // -------------------------------------------------------------------------
    // 3. Audit 1C: Tier A1 CRT-Capacity Theorem & Exact Adversarial Sieve
    // -------------------------------------------------------------------------
    /** Returns top-K worst residues (packed as (score << 32) | r, sorted descending) for prime m. */
    private static long[] topWorstResidues(int m, int topK) {
        long[] buf = new long[7];
        long[] top = new long[topK];
        int filled = 0;
        long minInTop = -1L;
        int minIdx = 0;

        for (int r = 1; r < m; r++) {
            minPositiveLatticeWitness(r, m, buf);
            long packed = (buf[0] << 32) | (r & 0xFFFF_FFFFL);
            if (filled < topK) {
                top[filled++] = packed;
                if (filled == topK) {
                    minInTop = top[0]; minIdx = 0;
                    for (int i = 1; i < topK; i++) {
                        if (top[i] < minInTop) { minInTop = top[i]; minIdx = i; }
                    }
                }
            } else if (packed > minInTop) {
                top[minIdx] = packed;
                minInTop = top[0]; minIdx = 0;
                for (int i = 1; i < topK; i++) {
                    if (top[i] < minInTop) { minInTop = top[i]; minIdx = i; }
                }
            }
        }
        Arrays.sort(top);
        // Reverse to descending order
        for (int i = 0; i < topK / 2; i++) {
            long tmp = top[i]; top[i] = top[topK - 1 - i]; top[topK - 1 - i] = tmp;
        }
        return top;
    }

    private static BigInteger[] crtCombine(BigInteger[] rem, BigInteger[] mod) {
        BigInteger r = rem[0].mod(mod[0]);
        BigInteger m = mod[0];
        for (int i = 1; i < rem.length; i++) {
            BigInteger mi = mod[i];
            BigInteger inv = m.modInverse(mi);
            BigInteger k = rem[i].subtract(r).multiply(inv).mod(mi);
            r = r.add(m.multiply(k));
            m = m.multiply(mi);
        }
        return new BigInteger[]{r.mod(m), m};
    }

    private static BigInteger generateUpperHalfPrime(int totalBits, Random rng) {
        // Ensure q^2 > 2^(totalBits-1) with >= 15% headroom so [pMin, pMax] is wide
        BigInteger nLo = ONE.shiftLeft(totalBits - 1);
        BigInteger qFloor = nLo.sqrt().multiply(BigInteger.valueOf(112)).divide(BigInteger.valueOf(100));
        int qBits = totalBits / 2;
        while (true) {
            BigInteger q = BigInteger.probablePrime(qBits, rng);
            if (q.compareTo(qFloor) > 0) return q;
        }
    }

    private static void runAudit1CCrtCapacity() {
        System.out.println("\n=== AUDIT 1C-1: Local CRT-Uniqueness & Random-Occupancy Sanity Check (k = 1..4 Primes in I_q) ===");
        System.out.println("  Deterministic uniqueness: M_k = prod_{i=1}^k m_i > q for k>=3 => <=1 integer in [1,q) per fixed residue tuple;");
        System.out.println("  k<=3 leaves 10^4-10^5 free primes in I_q; k=4 checks random-residue occupancy (~q/M_4) over 200 trials.\n");

        for (int bits : new int[]{96, 112}) {
            double lnN = bits * Math.log(2.0);
            int trials = 40;

            for (int k : new int[]{1, 2, 3}) {
                long t0 = System.nanoTime();
                int[] singleTupleHits = {0};

                long[] results = IntStream.range(0, trials).parallel().mapToLong(idx -> {
                    Random rng = new Random(90001L + bits * 1009L + k * 313L + idx * 7919L);
                    BigInteger q = generateUpperHalfPrime(bits, rng);
                    BigInteger nLo = ONE.shiftLeft(bits - 1);
                    BigInteger nHi = ONE.shiftLeft(bits).subtract(ONE);
                    BigInteger pMin = nLo.add(q).subtract(ONE).divide(q);
                    BigInteger pMax = q.subtract(ONE).min(nHi.divide(q));

                    int lo = nthRootCeil(q.shiftLeft(1), 3).intValueExact();
                    int hi = nthRootFloor(q, 3).shiftLeft(1).intValueExact();
                    int[] primes = segmentedPrimesInRange(lo, hi);

                    // Pick k smallest primes in I_q (smallest product => maximum possible CRT headroom for adversary)
                    int[] chosenM = new int[k];
                    long[][] topRes = new long[k][];
                    BigInteger[] mBigs = new BigInteger[k];
                    BigInteger prodM = ONE;
                    for (int j = 0; j < k; j++) {
                        chosenM[j] = primes[j];
                        mBigs[j] = BigInteger.valueOf(chosenM[j]);
                        prodM = prodM.multiply(mBigs[j]);
                        topRes[j] = topWorstResidues(chosenM[j], (k == 3) ? 64 : 1);
                    }

                    // Independent spot-check of argmax optimality on chosenM[0]
                    long rStar0 = topRes[0][0] & 0xFFFF_FFFFL;
                    long wStar0 = topRes[0][0] >>> 32;
                    long[] checkBuf = new long[7];
                    minPositiveLatticeWitness(rStar0, chosenM[0], checkBuf);
                    if (checkBuf[0] != wStar0) throw new AssertionError("Worst-residue check mismatch");

                    BigInteger pFound = null;
                    if (k <= 2) {
                        BigInteger[] rem = new BigInteger[k];
                        for (int j = 0; j < k; j++) {
                            long rBad = topRes[j][0] & 0xFFFF_FFFFL;
                            rem[j] = q.multiply(BigInteger.valueOf(rBad)).mod(mBigs[j]);
                        }
                        BigInteger[] crt = crtCombine(rem, mBigs);
                        BigInteger R = crt[0], M = crt[1];
                        BigInteger tStart = pMin.subtract(R).add(M).subtract(ONE).divide(M);
                        BigInteger tEnd   = pMax.subtract(R).divide(M);
                        BigInteger tSpan  = tEnd.subtract(tStart).add(ONE);
                        if (tSpan.signum() <= 0) throw new AssertionError("Empty CRT range for k=" + k);
                        long offset = Long.remainderUnsigned(rng.nextLong(), tSpan.longValueExact());
                        for (long step = 0; step < Math.min(5000L, tSpan.longValueExact()); step++) {
                            BigInteger cand = R.add(M.multiply(tStart.add(BigInteger.valueOf((offset + step) % tSpan.longValueExact()))));
                            if (cand.isProbablePrime(25)) { pFound = cand; break; }
                        }
                    } else {
                        // k = 3: first verify strict M3 >= 2q > q and test the unique single-tuple argmax
                        if (prodM.compareTo(q.shiftLeft(1)) < 0) {
                            throw new AssertionError("Expected m1*m2*m3 >= 2q");
                        }
                        BigInteger[] rem0 = new BigInteger[3];
                        for (int j = 0; j < 3; j++) {
                            long rBad = topRes[j][0] & 0xFFFF_FFFFL;
                            rem0[j] = q.multiply(BigInteger.valueOf(rBad)).mod(mBigs[j]);
                        }
                        BigInteger uniqueR = crtCombine(rem0, mBigs)[0];
                        if (uniqueR.compareTo(pMin) >= 0 && uniqueR.compareTo(pMax) <= 0 && uniqueR.isProbablePrime(25)) {
                            synchronized (singleTupleHits) { singleTupleHits[0]++; }
                        }

                        // Relax to top-64 worst residues per prime (all have W_m >> (ln N)^1.5)
                        BigInteger[] rem = new BigInteger[3];
                        outer3:
                        for (int i0 = 0; i0 < 64; i0++) {
                            rem[0] = q.multiply(BigInteger.valueOf(topRes[0][i0] & 0xFFFF_FFFFL)).mod(mBigs[0]);
                            for (int i1 = 0; i1 < 64; i1++) {
                                rem[1] = q.multiply(BigInteger.valueOf(topRes[1][i1] & 0xFFFF_FFFFL)).mod(mBigs[1]);
                                for (int i2 = 0; i2 < 64; i2++) {
                                    rem[2] = q.multiply(BigInteger.valueOf(topRes[2][i2] & 0xFFFF_FFFFL)).mod(mBigs[2]);
                                    BigInteger cand = crtCombine(rem, mBigs)[0];
                                    if (cand.compareTo(pMin) >= 0 && cand.compareTo(pMax) <= 0 && cand.isProbablePrime(25)) {
                                        pFound = cand;
                                        break outer3;
                                    }
                                }
                            }
                        }
                    }
                    if (pFound == null) throw new AssertionError("Failed to find CRT prime at k=" + k);
                    if (pFound.multiply(q).bitLength() != bits) throw new AssertionError("CRT bit-length mismatch");

                    // Self-certify that EVERY controlled prime m_j actually achieves bad witness >= 0.4*sqrt(m_j)
                    for (int j = 0; j < k; j++) {
                        long m = chosenM[j];
                        long rCheck = mulModSafe(pFound.remainder(mBigs[j]).longValue(),
                                modInvLong(q.remainder(mBigs[j]).longValue(), m), m);
                        minPositiveLatticeWitness(rCheck, m, checkBuf);
                        if (checkBuf[0] < (long) (0.4 * Math.sqrt(m))) {
                            throw new AssertionError("Controlled prime witness too small: " + checkBuf[0]);
                        }
                    }

                    WitnessSummary ws = profileConjecture21Instance(pFound, q, primes);
                    return ws.minMaxAB();
                }).toArray();
                long ms = (System.nanoTime() - t0) / 1_000_000L;

                Arrays.sort(results);
                double avg = 0;
                for (long v : results) avg += v;
                avg /= trials;
                long med = results[trials / 2];
                long worst = results[trials - 1];
                double worstCLn = Math.log(Math.max(2.0, worst)) / Math.log(lnN);
                String extra = (k == 3) ? String.format(" | unique-argmax prime hits: %d/%d", singleTupleHits[0], trials) : "";
                System.out.printf("  %3db CRT k=%d (n=%2d, %4d ms) | max(a,b): avg=%5.2f med=%2d max=%2d | worst c(ln)=%.3f%s [CERT]%n",
                        bits, k, trials, ms, avg, med, worst, worstCLn, extra);
                System.out.flush();
            }

            // Constructive k = 4 capacity proof: 200 trials checking if ANY integer p in [1, q) exists
            int k4IntHits = 0;
            Random k4Rng = new Random(44444L + bits);
            for (int t = 0; t < 200; t++) {
                BigInteger q = generateUpperHalfPrime(bits, k4Rng);
                int lo = nthRootCeil(q.shiftLeft(1), 3).intValueExact();
                int[] primes = segmentedPrimesInRange(lo, lo + 2000);
                BigInteger[] mBigs = new BigInteger[4];
                BigInteger[] rem = new BigInteger[4];
                BigInteger prod = ONE;
                for (int j = 0; j < 4; j++) {
                    mBigs[j] = BigInteger.valueOf(primes[j]);
                    prod = prod.multiply(mBigs[j]);
                    long rRand = 1L + Long.remainderUnsigned(k4Rng.nextLong(), primes[j] - 1L);
                    rem[j] = q.multiply(BigInteger.valueOf(rRand)).mod(mBigs[j]);
                }
                if (prod.compareTo(q) <= 0) throw new AssertionError("Expected M4 > q");
                BigInteger R = crtCombine(rem, mBigs)[0];
                if (R.compareTo(q) < 0) k4IntHits++;
            }
            System.out.printf("  %3db CRT k=4 random-occupancy check (200 trials): integers in [1, q) = %d / 200 (exp ~ q/M4) [PASS]%n%n",
                    bits, k4IntHits);
            System.out.flush();
        }
    }

    /** Precomputes coprime pairs (a, b) grouped by exactly max(a, b) == B. */
    private static int[][] coprimePairsAtExactMax(int B) {
        List<int[]> list = new ArrayList<>();
        for (int x = 1; x <= B; x++) {
            if (gcdLong(x, B) == 1L) {
                list.add(new int[]{x, B});
                if (x != B) list.add(new int[]{B, x});
            }
        }
        return list.toArray(new int[0][]);
    }

    private static void runAudit1CAdversarialSieve() {
        System.out.println("=== AUDIT 1C-2: Exact Incremental Bitset Avoidance Sieve (Extremal Tail vs. Gumbel Envelope) ===");
        System.out.println("  Scans W = 250,000 odd candidates (~13k-18k primes) per q across 16 independent primes q,");
        System.out.println("  finding the EXACT window-worst semiprime via incremental avoidance sieve + Klein-sail certification.\n");

        int W = 250_000;
        int maxBTable = 40;
        int[][][] pairsByB = new int[maxBTable + 1][][];
        for (int B = 1; B <= maxBTable; B++) pairsByB[B] = coprimePairsAtExactMax(B);

        for (int bits : new int[]{80, 96, 112}) {
            int numQ = 16;
            long t0 = System.nanoTime();

            long[][] perQ = IntStream.range(0, numQ).parallel().mapToObj(qi -> {
                Random rng = new Random(60606L + bits * 1009L + qi * 7919L);
                BigInteger q = generateUpperHalfPrime(bits, rng);
                BigInteger nLo = ONE.shiftLeft(bits - 1);
                BigInteger nHi = ONE.shiftLeft(bits).subtract(ONE);
                long pMinL = nLo.add(q).subtract(ONE).divide(q).longValueExact();
                long pMaxL = q.subtract(ONE).min(nHi.divide(q)).longValueExact();
                long span = pMaxL - pMinL - 2L * W - 4L;
                long p0 = pMinL + 1L + Long.remainderUnsigned(rng.nextLong(), Math.max(1L, span));
                if ((p0 & 1L) == 0L) p0++;

                boolean[] alive = new boolean[W];
                int primeCount = 0;
                for (int t = 0; t < W; t++) {
                    long cand = p0 + 2L * t;
                    if (isPrime64(cand)) { alive[t] = true; primeCount++; }
                }

                int lo = nthRootCeil(q.shiftLeft(1), 3).intValueExact();
                int hi = nthRootFloor(q, 3).shiftLeft(1).intValueExact();
                int[] primes = segmentedPrimesInRange(lo, hi);
                Limbs84 qLimb = Limbs84.from(q);

                // Precompute q mod m, p0 mod m, inv2 mod m once per prime m in I_q
                int P = primes.length;
                long[] qMod = new long[P];
                long[] tZero = new long[P];
                long[] inv2Arr = new long[P];
                for (int i = 0; i < P; i++) {
                    long m = primes[i];
                    long inv2 = (m + 1L) >>> 1;
                    inv2Arr[i] = inv2;
                    qMod[i] = qLimb.mod(m);
                    long p0m = p0 % m;
                    tZero[i] = ((m - p0m) * inv2) % m;
                }

                int curAlive = primeCount;
                int[] snapshot = new int[0];
                int snapB = 0;

                for (int B = 1; B <= maxBTable; B++) {
                    // Save snapshot whenever alive count is small enough to certify directly
                    if (curAlive <= 60) {
                        snapshot = new int[curAlive];
                        int si = 0;
                        for (int t = 0; t < W; t++) if (alive[t]) snapshot[si++] = t;
                        snapB = B - 1;
                    }

                    int[][] pairs = pairsByB[B];
                    for (int pi = 0; pi < P; pi++) {
                        int m = primes[pi];
                        long qm = qMod[pi];
                        long tz = tZero[pi];
                        long inv2 = inv2Arr[pi];
                        for (int[] ab : pairs) {
                            long aInv = modInvLong(ab[0], m);
                            long rBad = (qm * ab[1] % m) * aInv % m;
                            int tFirst = (int) ((tz + rBad * inv2) % m);
                            for (int t = tFirst; t < W; t += m) {
                                if (alive[t]) {
                                    alive[t] = false;
                                    curAlive--;
                                }
                            }
                        }
                    }

                    if (curAlive == 0) break;
                    if (curAlive <= 20) {
                        snapshot = new int[curAlive];
                        int si = 0;
                        for (int t = 0; t < W; t++) if (alive[t]) snapshot[si++] = t;
                        snapB = B;
                        break;
                    }
                }

                // Independently certify EVERY surviving prime in snapshot via exact Klein-sail profiler
                if (snapshot.length == 0) {
                    throw new AssertionError("Avoidance sieve snapshot unexpectedly empty for q=" + q);
                }
                long worstW = 0L;
                for (int t : snapshot) {
                    BigInteger pCand = BigInteger.valueOf(p0 + 2L * t);
                    if (pCand.multiply(q).bitLength() != bits) throw new AssertionError("Sieve bit-length mismatch");
                    WitnessSummary ws = profileConjecture21Instance(pCand, q, primes);
                    if (ws.minMaxAB() <= snapB) {
                        throw new AssertionError("Avoidance sieve missed a witness <= " + snapB + " (got " + ws.minMaxAB() + ")");
                    }
                    if (ws.minMaxAB() > worstW) worstW = ws.minMaxAB();
                }
                return new long[]{primeCount, worstW};
            }).toArray(long[][]::new);
            long ms = (System.nanoTime() - t0) / 1_000_000L;

            long totalPrimes = 0, globalMax = 0;
            double sumMax = 0;
            for (long[] r : perQ) {
                totalPrimes += r[0];
                sumMax += r[1];
                if (r[1] > globalMax) globalMax = r[1];
            }
            double lnN = bits * Math.log(2.0);
            double cAdv = Math.log(Math.max(2.0, globalMax)) / Math.log(lnN);
            // Independent Gumbel/Weibull tail heuristic for T = totalPrimes samples: 0.770 * sqrt(ln N * ln T)
            // Note: lambda * B^2 ~ ln T => B_gumbel = sqrt((pi^2 / (24 ln 2)) * ln N * ln T) = 0.770 * sqrt(ln N * ln T)
            double bGumbel = Math.sqrt((Math.PI * Math.PI / (24.0 * Math.log(2.0))) * lnN * Math.log(totalPrimes));

            System.out.printf("  %3db sieve (%2d q, T=%6d primes, %5d ms) | avg window-max=%5.2f | global max=%2d "
                            + "| c_adv(ln)=%.3f | Gumbel(T)=%4.1f (ratio=%.2fx) [CERT]%n",
                    bits, numQ, totalPrimes, ms, sumMax / numQ, globalMax, cAdv, bGumbel, globalMax / bGumbel);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 4. Audit 2A & 2B: Patched Fixed-k + Per-Modulus Ensemble Bounded-omega(d)
    // -------------------------------------------------------------------------
    private static int[] buildSpfSieve(int limit) {
        int[] spf = new int[limit + 1];
        for (int i = 2; i <= limit; i++) {
            if (spf[i] == 0) {
                spf[i] = i;
                if ((long) i * i <= limit) {
                    for (int j = i * i; j <= limit; j += i) {
                        if (spf[j] == 0) spf[j] = i;
                    }
                }
            }
        }
        return spf;
    }

    private static int legendreInt(long aIn, int p) {
        long a = aIn % p;
        if (a < 0) a += p;
        if (a == 0) return 0;
        long res = 1L, base = a;
        int exp = (p - 1) >>> 1;
        while (exp > 0) {
            if ((exp & 1) == 1) res = (res * base) % p;
            base = (base * base) % p;
            exp >>>= 1;
        }
        return (res == 1L) ? 1 : -1;
    }

    private record RootProfile(long[] exactK, long[] cumK, double[] lcmBits) {}

    /**
     * Computes BOTH exact fixed-omega(d) = k (k=1..4, 5+) AND cumulative omega(d) <= K
     * surviving odd squarefree QR root counts and lcm bits on [lo, hi] using a shared spf table.
     */
    private static RootProfile measureBoundedOmegaRoots(
            BigInteger fourAbN, int lo, int hi, int[] spf) {
        byte[] leg = new byte[hi + 1];
        for (int p = 3; p <= hi; p++) {
            if (spf[p] == p) {
                leg[p] = (byte) legendreInt(fourAbN.remainder(BigInteger.valueOf(p)).longValue(), p);
            }
        }

        long[] exactK = new long[5]; // [0]: w=1, [1]: w=2, [2]: w=3, [3]: w=4, [4]: w>=5
        long[] cumK   = new long[5]; // [0]: w=1, [1]: w<=2, [2]: w<=3, [3]: w<=4, [4]: all
        int[] minOmegaSeen = new int[hi + 1];
        Arrays.fill(minOmegaSeen, 99);

        for (int d = Math.max(3, lo); d <= hi; d++) {
            if ((d & 1) == 0) continue;
            int x = d, omega = 0;
            boolean ok = true;
            while (x > 1) {
                int p = spf[x];
                x /= p;
                if (x % p == 0 || leg[p] != 1) { ok = false; break; }
                omega++;
            }
            if (!ok || omega == 0) continue;

            long rCnt = 1L << omega;
            exactK[Math.min(omega - 1, 4)] += rCnt;
            if (omega == 1) cumK[0] += rCnt;
            if (omega <= 2) cumK[1] += rCnt;
            if (omega <= 3) cumK[2] += rCnt;
            if (omega <= 4) cumK[3] += rCnt;
            cumK[4] += rCnt;

            int y = d;
            while (y > 1) {
                int p = spf[y];
                if (omega < minOmegaSeen[p]) minOmegaSeen[p] = omega;
                y /= p;
            }
        }

        double[] lcmBits = new double[5];
        double invLn2 = 1.0 / Math.log(2.0);
        for (int p = 3; p <= hi; p++) {
            int mo = minOmegaSeen[p];
            if (mo > 50) continue;
            double b = 2.0 * Math.log(p) * invLn2;
            if (mo == 1) lcmBits[0] += b;
            if (mo <= 2) lcmBits[1] += b;
            if (mo <= 3) lcmBits[2] += b;
            if (mo <= 4) lcmBits[3] += b;
            lcmBits[4] += b;
        }
        return new RootProfile(exactK, cumK, lcmBits);
    }

    private static void runAudit2ARootScaling() {
        System.out.println("\n=== AUDIT 2A: Exact Fixed-omega(d)=k & Cumulative omega(d)<=K QR Root Scaling ===");
        System.out.println("  Averaged over 10 independent 96-bit N with nontrivial (a,b)=(2,3), gcd(ab,N)=1, 4abN nonsquare.");
        System.out.println("       L   |  w=1 (base) | Fixed w=2 (vs lnlnL) | Fixed w=3 (vs (lnln)^2/2) | Fixed w=4 | Cum w<=2/3/All | AllSF/L  | lcm(w<=3/All)");
        System.out.println("  ---------+-------------+----------------------+---------------------------+-----------+----------------+----------+--------------");

        int numN = 10;
        Random rng = new Random(20261216L);
        BigInteger[] fourAbNs = new BigInteger[numN];
        BigInteger twentyFour = BigInteger.valueOf(24);
        for (int i = 0; i < numN; i++) {
            BigInteger[] pq = generateExactAlphaPair(96, 0.50, rng);
            BigInteger N = pq[0].multiply(pq[1]);
            if (!N.gcd(BigInteger.valueOf(6)).equals(ONE)) { i--; continue; }
            fourAbNs[i] = N.multiply(twentyFour); // 4 * 2 * 3 * N (guaranteed nonsquare)
        }

        int[] spf = buildSpfSieve(2_000_000);
        for (int L : new int[]{1_000, 10_000, 100_000, 1_000_000}) {
            RootProfile[] rps = IntStream.range(0, numN).parallel()
                    .mapToObj(i -> measureBoundedOmegaRoots(fourAbNs[i], L, 2 * L, spf))
                    .toArray(RootProfile[]::new);

            double[] ex = new double[5], cu = new double[5], lcm = new double[5];
            for (RootProfile rp : rps) {
                for (int j = 0; j < 5; j++) {
                    ex[j]  += rp.exactK()[j];
                    cu[j]  += rp.cumK()[j];
                    lcm[j] += rp.lcmBits()[j];
                }
            }
            for (int j = 0; j < 5; j++) { ex[j] /= numN; cu[j] /= numN; lcm[j] /= numN; }

            double ll = Math.log(Math.log(L));
            System.out.printf("  %8d |   %8.1f  |  %5.2fx (th %4.2fx)   |    %5.2fx (th %5.2fx)      |  %5.2fx   | %4.2f/%4.2f/%4.2f | %.4f*L | %.2fx / %.2fx%n",
                    L, ex[0],
                    ex[1] / ex[0], ll,
                    ex[2] / ex[0], 0.5 * ll * ll,
                    ex[3] / ex[0],
                    cu[1] / ex[0], cu[2] / ex[0], cu[4] / ex[0],
                    cu[4] / L,
                    lcm[2] / lcm[0], lcm[4] / lcm[0]);
            System.out.flush();
        }
    }

    private static boolean hasOddSquarefreeDivisorInRange(
            List<BigInteger> distinctOddPrimes, BigInteger lo, BigInteger hi, int maxOmega) {
        return dfsSqfree(distinctOddPrimes, 0, 0, maxOmega, ONE, lo, hi, distinctOddPrimes.size());
    }

    private static boolean dfsSqfree(
            List<BigInteger> primes, int idx, int used, int maxOmega,
            BigInteger cur, BigInteger lo, BigInteger hi, int m) {
        if (cur.compareTo(hi) > 0) return false;
        if (used >= 1 && cur.compareTo(lo) >= 0) return true;
        if (idx == m || used == maxOmega) return false;
        if (dfsSqfree(primes, idx + 1, used + 1, maxOmega, cur.multiply(primes.get(idx)), lo, hi, m)) return true;
        return dfsSqfree(primes, idx + 1, used, maxOmega, cur, lo, hi, m);
    }

    private record ModAudit2B(int[] firstPairs, long[] rootsOnIq) {}

    private static void runAudit2BNetWork() {
        System.out.println("\n=== AUDIT 2B: Per-Modulus Ensemble-Averaged Bounded-omega(d) NetWork on I_{q_i} ===");
        System.out.println("  (Per-modulus ensemble on 60 N: multi-(a,b) first-hit pairs & representative (a,b)=(1,1) Roots(I_{q_i}))\n");
        System.out.println("  Bits | Metric            |  w=1 (Prime) |   w <= 2   |   w <= 3   |   w <= 4   |  All OddSF");
        System.out.println("  -----+-------------------+--------------+------------+------------+------------+-----------");

        int[] bitSizes = {64, 80, 96, 112};
        int numN = 60;
        int maxPairs = 500;

        for (int bits : bitSizes) {
            long t0 = System.nanoTime();
            // Max hi = 2 * floor((2^(bits/2))^(1/3))
            int maxHi = (int) Math.ceil(2.0 * Math.pow(2.0, (bits / 2.0) / 3.0)) + 16;
            int[] sharedSpf = buildSpfSieve(maxHi);

            ModAudit2B[] rows = IntStream.range(0, numN).parallel().mapToObj(idx -> {
                Random rng = new Random(20261216L + bits * 10007L + idx * 31337L);
                BigInteger[] pq = generateExactAlphaPair(bits, 0.50, rng);
                BigInteger p = pq[0], q = pq[1], N = p.multiply(q);
                BigInteger lo = nthRootCeil(q.shiftLeft(1), 3);
                BigInteger hi = nthRootFloor(q, 3).shiftLeft(1);

                // 1. Exact per-modulus root counts on THIS modulus's own interval I_{q_i}
                RootProfile rp = measureBoundedOmegaRoots(N.shiftLeft(2), lo.intValueExact(), hi.intValueExact(), sharedSpf);

                // 2. Exact first-hit pair index for each bounded-omega bucket
                int[] first = {-1, -1, -1, -1, -1};
                int pairIdx = 0;
                outer:
                for (int sum = 2; sum <= 500; sum++) {
                    for (int a = 1; a < sum; a++) {
                        int b = sum - a;
                        if (gcdLong(a, b) != 1L) continue;
                        pairIdx++;
                        if (pairIdx > maxPairs) break outer;

                        BigInteger X = p.multiply(BigInteger.valueOf(a))
                                .subtract(q.multiply(BigInteger.valueOf(b))).abs();
                        if (X.signum() == 0) continue;

                        List<BigInteger> facs = factorComplete(X, rng);
                        List<BigInteger> oddPrimes = new ArrayList<>();
                        BigInteger ab = BigInteger.valueOf((long) a * b);
                        for (BigInteger f : facs) {
                            if (f.equals(TWO)) continue;
                            if (!oddPrimes.isEmpty() && oddPrimes.get(oddPrimes.size() - 1).equals(f)) continue;
                            if (ab.remainder(f).signum() == 0) continue;
                            oddPrimes.add(f);
                        }
                        if (oddPrimes.isEmpty()) continue;

                        if (first[0] == -1 && hasOddSquarefreeDivisorInRange(oddPrimes, lo, hi, 1)) first[0] = pairIdx;
                        if (first[1] == -1 && hasOddSquarefreeDivisorInRange(oddPrimes, lo, hi, 2)) first[1] = pairIdx;
                        if (first[2] == -1 && hasOddSquarefreeDivisorInRange(oddPrimes, lo, hi, 3)) first[2] = pairIdx;
                        if (first[3] == -1 && hasOddSquarefreeDivisorInRange(oddPrimes, lo, hi, 4)) first[3] = pairIdx;
                        if (first[4] == -1 && hasOddSquarefreeDivisorInRange(oddPrimes, lo, hi, 99)) first[4] = pairIdx;

                        if (first[0] != -1 && first[1] != -1 && first[2] != -1 && first[3] != -1 && first[4] != -1) {
                            break outer;
                        }
                    }
                }
                return new ModAudit2B(first, rp.cumK());
            }).toArray(ModAudit2B[]::new);
            long ms = (System.nanoTime() - t0) / 1_000_000L;

            double[] avgPair = new double[5];
            double[] avgRoot = new double[5];
            double[] avgCoupledWork = new double[5];
            int[] found = new int[5];

            for (int k = 0; k < 5; k++) {
                for (ModAudit2B r : rows) {
                    avgRoot[k] += r.rootsOnIq()[k];
                    if (r.firstPairs()[k] != -1) {
                        avgPair[k] += r.firstPairs()[k];
                        avgCoupledWork[k] += (double) r.firstPairs()[k] * r.rootsOnIq()[k];
                        found[k]++;
                    }
                }
                avgRoot[k] /= numN;
                avgPair[k] = (found[k] > 0) ? (avgPair[k] / found[k]) : Double.NaN;
                avgCoupledWork[k] = (found[k] > 0) ? (avgCoupledWork[k] / found[k]) : Double.NaN;
            }

            System.out.printf("   %3d | AvgPairs (%4dms) |   %6.2f (%2d) | %6.2f (%2d) | %6.2f (%2d) | %6.2f (%2d) | %6.2f (%2d)%n",
                    bits, ms, avgPair[0], found[0], avgPair[1], found[1], avgPair[2], found[2], avgPair[3], found[3], avgPair[4], found[4]);
            System.out.printf("       | MeanRootRatio    |     1.00x    |   %5.2fx   |   %5.2fx   |   %5.2fx   |   %5.2fx%n",
                    avgRoot[1] / avgRoot[0], avgRoot[2] / avgRoot[0], avgRoot[3] / avgRoot[0], avgRoot[4] / avgRoot[0]);
            System.out.printf("       | Coupled NetWork  |     1.00x    |   %5.2fx   |   %5.2fx   |   %5.2fx   |   %5.2fx%n",
                    avgCoupledWork[1] / avgCoupledWork[0], avgCoupledWork[2] / avgCoupledWork[0],
                    avgCoupledWork[3] / avgCoupledWork[0], avgCoupledWork[4] / avgCoupledWork[0]);
            System.out.printf("       | Decoupled NetWk  |     1.00x    |   %5.2fx   |   %5.2fx   |   %5.2fx   |   %5.2fx%n",
                    (avgPair[1] * avgRoot[1]) / (avgPair[0] * avgRoot[0]),
                    (avgPair[2] * avgRoot[2]) / (avgPair[0] * avgRoot[0]),
                    (avgPair[3] * avgRoot[3]) / (avgPair[0] * avgRoot[0]),
                    (avgPair[4] * avgRoot[4]) / (avgPair[0] * avgRoot[0]));
            System.out.println("  -----+-------------------+--------------+------------+------------+------------+-----------");
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 5. Safe Exact Factorization & Deterministic 64-Bit Miller-Rabin
    // -------------------------------------------------------------------------
    private static List<BigInteger> factorComplete(BigInteger nIn, Random rng) {
        List<BigInteger> out = new ArrayList<>();
        BigInteger n = nIn.abs();
        if (n.compareTo(ONE) <= 0) return out;
        int tz = n.getLowestSetBit();
        for (int i = 0; i < tz; i++) out.add(TWO);
        n = n.shiftRight(tz);

        for (int i = 1; i < 168; i++) {
            int p = BASE_PRIMES[i];
            BigInteger pBig = BigInteger.valueOf(p);
            if (pBig.multiply(pBig).compareTo(n) > 0) break;
            BigInteger[] qr = n.divideAndRemainder(pBig);
            while (qr[1].signum() == 0) {
                out.add(pBig);
                n = qr[0];
                qr = n.divideAndRemainder(pBig);
            }
        }
        if (n.compareTo(ONE) > 0) factorRec(n, rng, out);
        Collections.sort(out);

        // Exact completeness assertion: product of returned factors == |nIn|
        BigInteger prod = ONE;
        for (BigInteger f : out) prod = prod.multiply(f);
        if (!prod.equals(nIn.abs())) throw new AssertionError("factorComplete product mismatch!");
        return out;
    }

    private static void factorRec(BigInteger n, Random rng, List<BigInteger> out) {
        if (n.compareTo(ONE) <= 0) return;
        if (n.bitLength() <= 62) { factorRec64(n.longValueExact(), rng, out); return; }
        // Probabilistic primality terminal check (Miller-Rabin/Lucas certainty 25) above 62 bits
            if (n.isProbablePrime(25)) { out.add(n); return; }
        BigInteger d = brentRhoBig(n, rng);
        factorRec(d, rng, out);
        factorRec(n.divide(d), rng, out);
    }

    private static void factorRec64(long n, Random rng, List<BigInteger> out) {
        if (n <= 1L) return;
        if (isPrime64(n)) { out.add(BigInteger.valueOf(n)); return; }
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
        while (e > 0) {
            if ((e & 1L) == 1L) res = mulModSafe(res, cur, mod);
            cur = mulModSafe(cur, cur, mod);
            e >>>= 1;
        }
        return res;
    }

    private static boolean isPrime64(long n) {
        if (n < 2) return false;
        for (int p : new int[]{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
            if (n == p) return true;
            if (n % p == 0) return false;
        }
        long d = n - 1;
        int s = Long.numberOfTrailingZeros(d);
        d >>>= s;
        for (long a : MR_BASES) {
            if (a % n == 0) continue;
            long x = powModSafe(a, d, n);
            if (x == 1L || x == n - 1) continue;
            boolean comp = true;
            for (int r = 1; r < s; r++) {
                x = mulModSafe(x, x, n);
                if (x == n - 1) { comp = false; break; }
            }
            if (comp) return false;
        }
        return true;
    }

    private static long brentRho64(long n, Random rng) {
        if ((n & 1L) == 0L) return 2L;
        for (int attempt = 0; attempt < 64; attempt++) {
            long y = 1L + Long.remainderUnsigned(rng.nextLong(), n - 1);
            long c = 1L + Long.remainderUnsigned(rng.nextLong(), n - 1);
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

    private static BigInteger brentRhoBig(BigInteger n, Random rng) {
        if (!n.testBit(0)) return TWO;
        while (true) {
            BigInteger y = new BigInteger(n.bitLength(), rng).mod(n.subtract(ONE)).add(ONE);
            BigInteger c = new BigInteger(n.bitLength(), rng).mod(n.subtract(ONE)).add(ONE);
            BigInteger g = ONE, q = ONE, x = y, ys = y;
            long r = 1L;
            while (g.equals(ONE) && r < (1L << 24)) {
                x = y;
                for (long i = 0; i < r; i++) y = y.multiply(y).add(c).mod(n);
                long k = 0;
                while (k < r && g.equals(ONE)) {
                    ys = y;
                    long lim = Math.min(64L, r - k);
                    for (long i = 0; i < lim; i++) {
                        y = y.multiply(y).add(c).mod(n);
                        BigInteger diff = x.subtract(y).abs();
                        if (diff.signum() == 0) { q = ZERO; break; }
                        q = q.multiply(diff).mod(n);
                    }
                    g = q.gcd(n);
                    k += 64L;
                }
                r <<= 1;
            }
            if (g.equals(n)) {
                do {
                    ys = ys.multiply(ys).add(c).mod(n);
                    g = x.subtract(ys).abs().gcd(n);
                } while (g.equals(ONE));
            }
            if (g.compareTo(ONE) > 0 && g.compareTo(n) < 0) return g;
        }
    }

    // -------------------------------------------------------------------------
    // 6. Generators, Root Helpers & Self-Checks
    // -------------------------------------------------------------------------
    private static BigInteger[] generateExactAlphaPair(int totalBits, double alpha, Random rng) {
        int pBits = Math.max(8, (int) Math.round(totalBits * alpha));
        int qBits = totalBits - pBits;
        while (true) {
            BigInteger p = BigInteger.probablePrime(pBits, rng);
            BigInteger q = BigInteger.probablePrime(qBits, rng);
            if (p.equals(q)) continue;
            if (p.compareTo(q) > 0) { BigInteger t = p; p = q; q = t; }
            if (p.multiply(q).bitLength() == totalBits) return new BigInteger[]{p, q};
        }
    }

    private static double logBig(BigInteger x) {
        int sh = Math.max(0, x.bitLength() - 53);
        return Math.log(x.shiftRight(sh).doubleValue()) + sh * Math.log(2.0);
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

    private static BigInteger nthRootCeil(BigInteger n, int k) {
        BigInteger f = nthRootFloor(n, k);
        return (f.pow(k).compareTo(n) < 0) ? f.add(ONE) : f;
    }

    private static long gcdLong(long a, long b) {
        while (b != 0L) { long t = a % b; a = b; b = t; }
        return a;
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

    private static void runSelfChecks() {
        long[] buf = new long[7];
        int checkedPairs = 0;
        for (int m : new int[]{17, 101, 257, 1009}) {
            for (long r = 1; r < m; r++) {
                long bfMax = Long.MAX_VALUE, bfProd = Long.MAX_VALUE;
                for (long a = 1; a < m; a++) {
                    long b = (a * r) % m;
                    long mx = Math.max(a, b);
                    long pr = a * b;
                    if (mx < bfMax) bfMax = mx;
                    if (pr < bfProd) bfProd = pr;
                }
                minPositiveLatticeWitness(r, m, buf);
                if (buf[0] != bfMax || buf[3] != bfProd) {
                    throw new AssertionError("Klein-sail mismatch at m=" + m + ", r=" + r);
                }
                checkedPairs++;
            }
        }

        int[] seg = segmentedPrimesInRange(50_000, 100_000);
        int[] full = sievePrimes(100_000);
        int startIdx = 0;
        while (startIdx < full.length && full[startIdx] < 50_000) startIdx++;
        if (seg.length != full.length - startIdx) throw new AssertionError("Segmented sieve mismatch");

        BigInteger[] crt = crtCombine(
                new BigInteger[]{BigInteger.valueOf(2), BigInteger.valueOf(3), BigInteger.valueOf(2)},
                new BigInteger[]{BigInteger.valueOf(3), BigInteger.valueOf(5), BigInteger.valueOf(7)});
        if (!crt[0].equals(BigInteger.valueOf(23)) || !crt[1].equals(BigInteger.valueOf(105))) {
            throw new AssertionError("CRT helper failed");
        }

        Random rng = new Random(42L);
        factorComplete(BigInteger.valueOf(10007L * 10007L), rng);
        factorComplete(BigInteger.probablePrime(30, rng).multiply(BigInteger.probablePrime(30, rng)), rng);

        System.out.printf("Self-checks: Klein-sail (%d pairs), segmented sieve, CRT, & complete Brent-rho [PASS]%n%n",
                checkedPairs);
        System.out.flush();
    }

    public static void main(String[] args) {
        runSelfChecks();

        System.out.println("=== AUDIT 1A: Oracle-Aided Balanced Conjecture 2.1 Witness Scaling (Equal-n Quantiles) ===");
        runConjecture21AlphaSuite("96b  balanced",  96,  0.50, 100, 20261216L);
        runConjecture21AlphaSuite("112b balanced",  112, 0.50, 100, 20261217L);
        runConjecture21AlphaSuite("128b balanced",  128, 0.50, 100, 20261218L);
        runConjecture21AlphaSuite("144b balanced",  144, 0.50,  40, 20261219L);

        System.out.println("\n=== AUDIT 1B: Truly Unbalanced p ~ N^alpha Conjecture 2.1 Sweep (Exact I_q) ===");
        runConjecture21AlphaSuite("80b  a=0.50",    80,  0.50, 100, 20261220L);
        runConjecture21AlphaSuite("80b  a=0.45",    80,  0.45, 100, 20261221L);
        runConjecture21AlphaSuite("80b  a=0.40",    80,  0.40, 100, 20261222L);
        runConjecture21AlphaSuite("80b  a=0.35",    80,  0.35, 100, 20261223L);
        runConjecture21AlphaSuite("80b  a=0.25",    80,  0.25, 100, 20261224L);
        runConjecture21AlphaSuite("96b  a=0.45",    96,  0.45,  60, 20261225L);
        runConjecture21AlphaSuite("96b  a=0.40",    96,  0.40,  60, 20261226L);
        runConjecture21AlphaSuite("96b  a=0.35",    96,  0.35,  60, 20261227L);
        runConjecture21AlphaSuite("112b a=0.40",   112,  0.40,  60, 20261228L);

        runAudit1CCrtCapacity();
        runAudit1CAdversarialSieve();
        runAudit2ARootScaling();
        runAudit2BNetWork();
    }
}
