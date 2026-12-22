import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Comparator;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.stream.IntStream;

/**
 * DivisorCoverLab (JDK 21+, tested on JDK 27)
 *
 * Priority 1 falsification and discovery harness for the Strong Prefactored
 * (alpha, beta)-Divisor Conjecture (Umans & Wang, arXiv:2511.10851) at the
 * post-Hertner (hexagon:2612.00785v1, Dec 7, 2026) open frontier:
 *   - U0: Unstructured greedy set A (|A| = m^2, no S-T constraint; Chebyshev baseline)
 *   - F1: Rank-1 AP (He-Sahai refuted baseline)
 *   - F2: Rank-2 GAP (dim S=1, dim T=1; Hertner Dec 2026 refuted baseline)
 *   - F3: Rank-3 GAP (dim S=2, dim T=1; open at balanced alpha=beta=1/3)
 *   - F4: Rank-4 GAP (dim S=2, dim T=2; open at balanced alpha=beta=1/3)
 *   - F5: Symbolically prefactored cyclotomic power differences x^k - y^k (k in {2,3,4,6})
 *   - F6: Unconstrained CRT-guided evolutionary difference set S - T
 *
 * Enforces strict Umans-Wang positivity: 1 <= max(T) < min(S) <= H = floor(exp(c * n^(1/3))).
 */
public final class DivisorCoverLab {

    // Deterministic 64-bit Miller-Rabin bases (Sinclair 2011; exact for all < 2^64)
    private static final long[] MR_BASES = {2L, 325L, 9375L, 28178L, 450775L, 9780504L, 1795265022L};
    private static final int[] SMALL_PRIMES = sievePrimes(20_000);

    // -------------------------------------------------------------------------
    // 1. Target Instance Metadata & Exact Fast Coverage Evaluator
    // -------------------------------------------------------------------------
    private static final class TargetSet {
        final int n;
        final int halfN;             // exact cover of (halfN, n] <=> exact cover of [1, n]
        final int[] upperAll;        // {halfN+1 .. n}
        final int[] primesAll;       // all primes in [2, n]
        final int[] hardSemiprimes;  // pq <= n with p, q in (0.5*sqrt(n), sqrt(n)]
        final int[] fastSample;      // 256 stratified targets for fast Stage-1 screening
        final double psiN;           // exact ln lcm(1..n)

        TargetSet(int n) {
            this.n = n;
            this.halfN = n / 2;
            this.upperAll = new int[n - halfN];
            for (int d = halfN + 1; d <= n; d++) upperAll[d - halfN - 1] = d;

            boolean[] isPrime = new boolean[n + 1];
            Arrays.fill(isPrime, true);
            isPrime[0] = isPrime[1] = false;
            for (int i = 2; i * i <= n; i++) {
                if (isPrime[i]) for (int j = i * i; j <= n; j += i) isPrime[j] = false;
            }
            List<Integer> pList = new ArrayList<>();
            double psi = 0.0;
            for (int i = 2; i <= n; i++) {
                if (isPrime[i]) {
                    pList.add(i);
                    long pk = i;
                    while (pk <= n) { psi += Math.log(i); pk *= i; }
                }
            }
            this.primesAll = pList.stream().mapToInt(Integer::intValue).toArray();
            this.psiN = psi;

            int sqrtN = (int) Math.floor(Math.sqrt(n));
            int loP = Math.max(2, sqrtN / 2 + 1);
            List<Integer> sp = new ArrayList<>();
            for (int i = 0; i < primesAll.length; i++) {
                int p = primesAll[i];
                if (p < loP) continue;
                if (p > sqrtN) break;
                for (int j = i; j < primesAll.length; j++) {
                    int q = primesAll[j];
                    if (q > sqrtN) break;
                    long pq = (long) p * q;
                    if (pq <= n) sp.add((int) pq);
                }
            }
            this.hardSemiprimes = sp.stream().mapToInt(Integer::intValue).toArray();

            Set<Integer> samp = new HashSet<>(512);
            int pTake = Math.min(96, primesAll.length);
            for (int i = 0; i < pTake; i++) samp.add(primesAll[primesAll.length - 1 - i]);
            int spTake = Math.min(96, hardSemiprimes.length);
            for (int i = 0; i < spTake; i++) {
                samp.add(hardSemiprimes[(i * hardSemiprimes.length) / spTake]);
            }
            Random rng = new Random(0xC0FFEE1234L ^ n);
            while (samp.size() < Math.min(256, upperAll.length)) {
                samp.add(halfN + 1 + rng.nextInt(n - halfN));
            }
            this.fastSample = samp.stream().mapToInt(Integer::intValue).toArray();
            Arrays.sort(this.fastSample);
        }
    }

    /** Thread-local reusable scratchpad for O(|S| + |T|) exact divisibility checks. */
    private static final class Scratch {
        final int[] stamp;
        final long[] maxS;
        int curStamp = 1;

        Scratch(int maxN) {
            this.stamp = new int[maxN + 1];
            this.maxS = new long[maxN + 1];
        }

        boolean covers(long[] S, long[] T, int d) {
            int st = ++curStamp;
            if (st == Integer.MAX_VALUE - 1) {
                Arrays.fill(stamp, 0);
                curStamp = 1;
                st = 1;
            }
            for (long s : S) {
                int r = (int) (s % d);
                if (stamp[r] != st || s > maxS[r]) {
                    stamp[r] = st;
                    maxS[r] = s;
                }
            }
            for (long t : T) {
                int r = (int) (t % d);
                if (stamp[r] == st && maxS[r] > t) return true;
            }
            return false;
        }

        int countCovered(long[] S, long[] T, int[] targets) {
            int hits = 0;
            for (int d : targets) if (covers(S, T, d)) hits++;
            return hits;
        }
    }

    private record Candidate(long[] S, long[] T, String desc, int sampleHits) {}

    private record AuditReport(
            String family,
            int sizeS,
            int sizeT,
            long maxElem,
            double fullCovPct,
            double primeCovPct,
            double hardSpCovPct,
            int firstUncovered,
            double smoothDiffPct,
            int maxPrimeFacBits,
            long ms
    ) {}

    // -------------------------------------------------------------------------
    // 2. Exact Self-Certification & Prefactorability Audit
    // -------------------------------------------------------------------------
    private static AuditReport certifyCandidate(
            String family, long[] S, long[] T, long H, TargetSet ts, long ms) {
        if (S.length == 0 || T.length == 0) {
            return new AuditReport(family, 0, 0, 0, 0, 0, 0, 1, 0, 0, ms);
        }

        long maxT = 0, minS = Long.MAX_VALUE, maxS = 0;
        for (long t : T) {
            if (t <= 0 || t > H) throw new AssertionError(family + ": T out of [1, H]: " + t);
            if (t > maxT) maxT = t;
        }
        for (long s : S) {
            if (s <= 0 || s > H) throw new AssertionError(family + ": S out of [1, H]: " + s);
            if (s < minS) minS = s;
            if (s > maxS) maxS = s;
        }
        if (minS <= maxT) {
            throw new AssertionError(family + ": Strict positivity violated: minS=" + minS + " <= maxT=" + maxT);
        }

        Scratch sc = new Scratch(ts.n);
        int fastUpperHits = sc.countCovered(S, T, ts.upperAll);
        int primeHits = sc.countCovered(S, T, ts.primesAll);
        int spHits = sc.countCovered(S, T, ts.hardSemiprimes);

        Set<Long> diffSet = new HashSet<>(S.length * T.length * 2);
        for (long s : S) {
            for (long t : T) {
                long diff = s - t;
                if (diff <= 0) throw new AssertionError("Non-positive difference");
                diffSet.add(diff);
            }
        }
        long[] diffs = diffSet.stream().mapToLong(Long::longValue).toArray();

        int bruteUpperHits = 0;
        for (int d : ts.upperAll) {
            for (long diff : diffs) {
                if (diff % d == 0) { bruteUpperHits++; break; }
            }
        }
        if (bruteUpperHits != fastUpperHits) {
            throw new AssertionError("Fast vs brute-force coverage mismatch: " + fastUpperHits + " vs " + bruteUpperHits);
        }

        int firstUncov = -1;
        for (int d = 1; d <= ts.n; d++) {
            if (!sc.covers(S, T, d)) { firstUncov = d; break; }
        }
        if (fastUpperHits == ts.upperAll.length && firstUncov != -1) {
            throw new AssertionError("Upper-half coverage invariant failed at d=" + firstUncov);
        }

        // Prefactorability audit: factor up to 256 distinct differences completely
        int sampleN = Math.min(256, diffs.length);
        int smoothCnt = 0;
        int maxPfBits = 0;
        Random rng = new Random(42L);
        for (int i = 0; i < sampleN; i++) {
            long val = diffs[(int) (((long) i * diffs.length) / sampleN)];
            long maxPf = largestPrimeFactor(val, rng);
            if (maxPf <= ts.n) smoothCnt++;
            int b = 64 - Long.numberOfLeadingZeros(maxPf);
            if (b > maxPfBits) maxPfBits = b;
        }

        return new AuditReport(
                family, S.length, T.length, Math.max(maxS, maxT),
                100.0 * fastUpperHits / ts.upperAll.length,
                100.0 * primeHits / ts.primesAll.length,
                ts.hardSemiprimes.length > 0 ? 100.0 * spHits / ts.hardSemiprimes.length : 100.0,
                firstUncov,
                100.0 * smoothCnt / Math.max(1, sampleN),
                maxPfBits,
                ms
        );
    }

    // -------------------------------------------------------------------------
    // 3. U0: Unstructured Greedy Set A (No S - T Constraint; Chebyshev Baseline)
    // -------------------------------------------------------------------------
    private static AuditReport runUnstructuredGreedyA(TargetSet ts, int maxL, long H) {
        long t0 = System.nanoTime();
        boolean[] cov = new boolean[ts.n + 1];
        long[] A = new long[maxL];
        int count = 0;

        for (int idx = 0; idx < maxL; idx++) {
            long prod = 1L;
            for (int d = ts.n; d > ts.halfN; d--) {
                if (cov[d]) continue;
                long g = gcdLong(prod, d);
                long mult = d / g;
                if (prod <= H / mult) {
                    prod *= mult;
                    cov[d] = true;
                }
            }
            if (prod == 1L) break;
            A[count++] = prod;
            for (int d = ts.halfN + 1; d <= ts.n; d++) {
                if (!cov[d] && prod % d == 0) cov[d] = true;
            }
        }
        long[] used = Arrays.copyOf(A, count);
        int upperHits = 0, primeHits = 0, spHits = 0, firstUncov = -1;
        for (int d : ts.upperAll) if (cov[d]) upperHits++;
        for (int p : ts.primesAll) {
            for (long a : used) if (a % p == 0) { primeHits++; break; }
        }
        for (int sp : ts.hardSemiprimes) {
            for (long a : used) if (a % sp == 0) { spHits++; break; }
        }
        for (int d = 1; d <= ts.n; d++) {
            boolean ok = false;
            for (long a : used) if (a % d == 0) { ok = true; break; }
            if (!ok) { firstUncov = d; break; }
        }
        long ms = (System.nanoTime() - t0) / 1_000_000L;
        return new AuditReport(
                "U0-GreedyA", count, 1, count > 0 ? used[0] : 0,
                100.0 * upperHits / ts.upperAll.length,
                100.0 * primeHits / ts.primesAll.length,
                100.0 * spHits / Math.max(1, ts.hardSemiprimes.length),
                firstUncov, 100.0, 64 - Long.numberOfLeadingZeros(ts.n), ms
        );
    }

    // -------------------------------------------------------------------------
    // 4. GAP Generators: F1 (Rank 1), F2 (Rank 2), F3 (Rank 3), F4 (Rank 4)
    // -------------------------------------------------------------------------
    private static long randLongIn(Random rng, long bound) {
        return Long.remainderUnsigned(rng.nextLong(), Math.max(1L, bound));
    }

    private static long randomStructuredStep(long maxStep, int mode, int n, Random rng) {
        if (maxStep <= 1L) return 1L;
        if (mode == 0) {
            long prod = 1L;
            int tries = 2 + rng.nextInt(10);
            for (int k = 0; k < tries; k++) {
                int p = SMALL_PRIMES[rng.nextInt(Math.min(40, SMALL_PRIMES.length))];
                if (prod <= maxStep / p) prod *= p;
            }
            return Math.max(1L, prod);
        } else if (mode == 1) {
            long prod = 1L;
            int maxPIdx = 0;
            while (maxPIdx + 1 < SMALL_PRIMES.length && SMALL_PRIMES[maxPIdx + 1] <= n) maxPIdx++;
            for (int k = 0; k < 5; k++) {
                int p = SMALL_PRIMES[rng.nextInt(Math.max(2, maxPIdx))];
                if (prod <= maxStep / p) prod *= p;
            }
            return Math.max(1L, prod);
        } else if (mode == 2) {
            double logV = rng.nextDouble() * Math.log(maxStep);
            return Math.max(1L, Math.min(maxStep, Math.round(Math.exp(logV))));
        } else {
            return 1L + randLongIn(rng, Math.min(maxStep, Math.max(16L, n)));
        }
    }

    private static long[] build1DGap(long base, long step, int len) {
        long[] out = new long[len];
        for (int i = 0; i < len; i++) out[i] = base + i * step;
        return out;
    }

    private static long[] build2DGap(long base, long u1, int l1, long u2, int l2) {
        long[] out = new long[l1 * l2];
        int idx = 0;
        for (int i = 0; i < l1; i++) {
            long row = base + i * u1;
            for (int j = 0; j < l2; j++) out[idx++] = row + j * u2;
        }
        return out;
    }

    private static int[] factorBox2D(int m, Random rng) {
        List<int[]> dims = new ArrayList<>();
        for (int a = 2; a * a <= m; a++) {
            int b = m / a;
            if (b >= 2) {
                dims.add(new int[]{a, b});
                if (a != b) dims.add(new int[]{b, a});
            }
        }
        if (dims.isEmpty()) return new int[]{1, m};
        return dims.get(rng.nextInt(dims.size()));
    }

    private static AuditReport searchGapFamily(
            String name, int rank, TargetSet ts, int m, long H, int numTrials, long seed) {
        long t0 = System.nanoTime();
        long halfH = H / 2;

        Candidate[] pool = IntStream.range(0, numTrials).parallel().mapToObj(tr -> {
            Random rng = new Random(seed ^ (rank * 1000003L) ^ (tr * 7919L));
            Scratch sc = new Scratch(ts.n);
            int mode = tr % 4;
            long[] S, T;

            if (rank == 1) {
                long maxStep = Math.max(1L, (H - 2) / Math.max(1L, (long) m * m));
                long step = randomStructuredStep(maxStep, mode, ts.n, rng);
                long spanT = (long) (m - 1) * step;
                long spanS = (long) (m - 1) * m * step;
                long maxBaseT = Math.max(1L, H - spanT - spanS - step - 1L);
                long t0Base = 1L + randLongIn(rng, Math.min(maxBaseT, Math.max(1L, H / 4)));
                long s0Min = t0Base + spanT + step;
                long s0Max = Math.max(s0Min, H - spanS);
                long s0Base = s0Min + ((s0Max > s0Min) ? randLongIn(rng, s0Max - s0Min + 1) : 0L);
                T = build1DGap(t0Base, step, m);
                S = build1DGap(s0Base, (long) m * step, m);
            } else if (rank == 2) {
                long maxStep = Math.max(1L, (halfH - 2) / Math.max(1, m - 1));
                long u = randomStructuredStep(maxStep, mode, ts.n, rng);
                long v = randomStructuredStep(maxStep, (mode + 1) % 4, ts.n, rng);
                long tMaxBase = Math.max(1L, halfH - (long) (m - 1) * v);
                long t0Base = 1L + randLongIn(rng, tMaxBase);
                long sMinBase = halfH + 1L;
                long sMaxBase = Math.max(sMinBase, H - (long) (m - 1) * u);
                long s0Base = sMinBase + randLongIn(rng, sMaxBase - sMinBase + 1);
                S = build1DGap(s0Base, u, m);
                T = build1DGap(t0Base, v, m);
            } else if (rank == 3) {
                int[] dS = factorBox2D(m, rng);
                long maxU1 = Math.max(1L, (halfH / 2 - 2) / Math.max(1, dS[0] - 1));
                long u1 = randomStructuredStep(maxU1, mode, ts.n, rng);
                long remS = Math.max(1L, halfH - 2 - (long) (dS[0] - 1) * u1);
                long u2 = randomStructuredStep(Math.max(1L, remS / Math.max(1, dS[1] - 1)), (mode + 1) % 4, ts.n, rng);
                long maxV = Math.max(1L, (halfH - 2) / Math.max(1, m - 1));
                long v = randomStructuredStep(maxV, (mode + 2) % 4, ts.n, rng);

                long tMaxBase = Math.max(1L, halfH - (long) (m - 1) * v);
                long t0Base = 1L + randLongIn(rng, tMaxBase);
                long spanS = (long) (dS[0] - 1) * u1 + (long) (dS[1] - 1) * u2;
                long sMinBase = halfH + 1L;
                long sMaxBase = Math.max(sMinBase, H - spanS);
                long s0Base = sMinBase + randLongIn(rng, sMaxBase - sMinBase + 1);
                S = build2DGap(s0Base, u1, dS[0], u2, dS[1]);
                T = build1DGap(t0Base, v, m);
            } else {
                int[] dS = factorBox2D(m, rng);
                int[] dT = factorBox2D(m, rng);
                long maxU1 = Math.max(1L, (halfH / 2 - 2) / Math.max(1, dS[0] - 1));
                long u1 = randomStructuredStep(maxU1, mode, ts.n, rng);
                long remS = Math.max(1L, halfH - 2 - (long) (dS[0] - 1) * u1);
                long u2 = randomStructuredStep(Math.max(1L, remS / Math.max(1, dS[1] - 1)), (mode + 1) % 4, ts.n, rng);

                long maxV1 = Math.max(1L, (halfH / 2 - 2) / Math.max(1, dT[0] - 1));
                long v1 = randomStructuredStep(maxV1, (mode + 2) % 4, ts.n, rng);
                long remT = Math.max(1L, halfH - 2 - (long) (dT[0] - 1) * v1);
                long v2 = randomStructuredStep(Math.max(1L, remT / Math.max(1, dT[1] - 1)), (mode + 3) % 4, ts.n, rng);

                long spanT = (long) (dT[0] - 1) * v1 + (long) (dT[1] - 1) * v2;
                long tMaxBase = Math.max(1L, halfH - spanT);
                long t0Base = 1L + randLongIn(rng, tMaxBase);
                long spanS = (long) (dS[0] - 1) * u1 + (long) (dS[1] - 1) * u2;
                long sMinBase = halfH + 1L;
                long sMaxBase = Math.max(sMinBase, H - spanS);
                long s0Base = sMinBase + randLongIn(rng, sMaxBase - sMinBase + 1);
                S = build2DGap(s0Base, u1, dS[0], u2, dS[1]);
                T = build2DGap(t0Base, v1, dT[0], v2, dT[1]);
            }

            int hits = sc.countCovered(S, T, ts.fastSample);
            return new Candidate(S, T, name, hits);
        }).toArray(Candidate[]::new);

        Arrays.sort(pool, Comparator.comparingInt(Candidate::sampleHits).reversed());
        int topK = Math.min(40, pool.length);
        Scratch sc = new Scratch(ts.n);
        Candidate best = pool[0];
        int bestExact = -1;
        for (int i = 0; i < topK; i++) {
            int exact = sc.countCovered(pool[i].S(), pool[i].T(), ts.upperAll);
            if (exact > bestExact) {
                bestExact = exact;
                best = pool[i];
            }
        }
        long ms = (System.nanoTime() - t0) / 1_000_000L;
        return certifyCandidate(name, best.S(), best.T(), H, ts, ms);
    }

    // -------------------------------------------------------------------------
    // 5. F5: Symbolically Prefactored Cyclotomic Power Sets x^k - y^k
    // -------------------------------------------------------------------------
    private static AuditReport searchCyclotomicPowers(
            TargetSet ts, int m, long H, int numTrials, long seed) {
        long t0 = System.nanoTime();
        int[] exponents = {2, 3, 4, 6};

        Candidate[] pool = IntStream.range(0, numTrials).parallel().mapToObj(tr -> {
            Random rng = new Random(seed ^ 0x5A17L ^ (tr * 104729L));
            Scratch sc = new Scratch(ts.n);
            int k = exponents[tr % exponents.length];
            long maxBase = nthRootFloorLong(H, k);
            if (maxBase < 2L * m + 4) k = 2;
            maxBase = nthRootFloorLong(H, k);
            long halfB = maxBase / 2;

            long[] X = new long[m];
            long[] Y = new long[m];
            int mode = (tr / exponents.length) % 3;

            if (mode == 0) {
                Set<Long> usedX = new HashSet<>(m * 2);
                Set<Long> usedY = new HashSet<>(m * 2);
                for (int i = 0; i < m; i++) {
                    long x;
                    do { x = halfB + 1 + randLongIn(rng, Math.max(1L, maxBase - halfB)); }
                    while (!usedX.add(x));
                    X[i] = x;
                    long y;
                    do { y = 1 + randLongIn(rng, Math.max(1L, halfB)); }
                    while (!usedY.add(y));
                    Y[i] = y;
                }
            } else if (mode == 1) {
                long maxStep = Math.max(1L, (halfB - 2) / Math.max(1, m - 1));
                long ux = randomStructuredStep(maxStep, 0, ts.n, rng);
                long uy = randomStructuredStep(maxStep, 1, ts.n, rng);
                long y0 = 1 + randLongIn(rng, Math.max(1L, halfB - (long) (m - 1) * uy));
                long x0 = halfB + 1 + randLongIn(rng, Math.max(1L, maxBase - halfB - (long) (m - 1) * ux));
                X = build1DGap(x0, ux, m);
                Y = build1DGap(y0, uy, m);
            } else {
                long xStart = Math.max(halfB + 1, maxBase - m - rng.nextInt(Math.max(1, (int) Math.min(1000, maxBase - halfB - m))));
                long yStart = Math.max(1L, halfB - m - rng.nextInt(Math.max(1, (int) Math.min(1000, halfB - m))));
                X = build1DGap(xStart, 1L, m);
                Y = build1DGap(yStart, 1L, m);
            }

            long[] S = new long[m];
            long[] T = new long[m];
            for (int i = 0; i < m; i++) {
                S[i] = powExactLong(X[i], k);
                T[i] = powExactLong(Y[i], k);
            }
            int hits = sc.countCovered(S, T, ts.fastSample);
            return new Candidate(S, T, "F5-Cyclo(k=" + k + ")", hits);
        }).toArray(Candidate[]::new);

        Arrays.sort(pool, Comparator.comparingInt(Candidate::sampleHits).reversed());
        int topK = Math.min(40, pool.length);
        Scratch sc = new Scratch(ts.n);
        Candidate best = pool[0];
        int bestExact = -1;
        for (int i = 0; i < topK; i++) {
            int exact = sc.countCovered(pool[i].S(), pool[i].T(), ts.upperAll);
            if (exact > bestExact) {
                bestExact = exact;
                best = pool[i];
            }
        }
        long ms = (System.nanoTime() - t0) / 1_000_000L;
        return certifyCandidate(best.desc(), best.S(), best.T(), H, ts, ms);
    }

    // -------------------------------------------------------------------------
    // 6. F6: Unconstrained CRT-Guided Evolutionary Difference Set (Ceiling Test)
    // -------------------------------------------------------------------------
    private static long crtPairInRange(long r1, long m1, long r2, long m2, long lo, long hi, Random rng) {
        long g = gcdLong(m1, m2);
        if ((r2 - r1) % g != 0) return -1L;
        BigInteger bm1 = BigInteger.valueOf(m1);
        BigInteger bm2 = BigInteger.valueOf(m2);
        BigInteger bg = BigInteger.valueOf(g);
        BigInteger m1g = bm1.divide(bg);
        BigInteger m2g = bm2.divide(bg);
        BigInteger lcm = m1g.multiply(bm2);
        if (lcm.compareTo(BigInteger.valueOf(hi)) > 0) return -1L;

        BigInteger inv = m1g.modInverse(m2g);
        BigInteger diff = BigInteger.valueOf(r2 - r1).divide(bg);
        BigInteger k = diff.multiply(inv).mod(m2g);
        BigInteger x0 = BigInteger.valueOf(r1).add(bm1.multiply(k)).mod(lcm);

        long modL = lcm.longValueExact();
        long x = x0.longValueExact();
        if (x < lo) {
            long steps = (lo - x + modL - 1) / modL;
            x += steps * modL;
        }
        if (x > hi) return -1L;
        long maxExtra = (hi - x) / modL;
        if (maxExtra > 0) x += randLongIn(rng, maxExtra + 1) * modL;
        return x;
    }

    private static AuditReport runUnconstrainedEvoST(TargetSet ts, int m, long H, long seed) {
        long t0 = System.nanoTime();
        Random rng = new Random(seed ^ 0xE70123L);
        long halfH = H / 2;
        Scratch sc = new Scratch(ts.n);

        long[] T = new long[m];
        long[] S = new long[m];
        for (int i = 0; i < m; i++) {
            T[i] = 1L + randLongIn(rng, halfH);
            S[i] = halfH + 1L + randLongIn(rng, H - halfH);
        }

        int[] focus = (ts.upperAll.length <= 2048) ? ts.upperAll : new int[512];
        if (focus != ts.upperAll) refreshFocus(ts, S, T, sc, focus, rng);

        int curScore = sc.countCovered(S, T, focus);
        int rounds = (ts.n <= 4096) ? 140 : 90;

        for (int r = 0; r < rounds; r++) {
            if (focus != ts.upperAll && r % 15 == 0) {
                refreshFocus(ts, S, T, sc, focus, rng);
                curScore = sc.countCovered(S, T, focus);
            }

            int[] uncov = new int[focus.length];
            int uCnt = 0;
            for (int d : focus) if (!sc.covers(S, T, d)) uncov[uCnt++] = d;
            if (uCnt == 0) {
                if (focus == ts.upperAll) break;
                refreshFocus(ts, S, T, sc, focus, rng);
                continue;
            }

            boolean mutateS = (r & 1) == 0;
            int idx = rng.nextInt(m);
            long origVal = mutateS ? S[idx] : T[idx];
            long bestVal = origVal;
            int bestScore = curScore;

            int proposals = 10;
            for (int pTry = 0; pTry < proposals; pTry++) {
                long candVal = -1L;
                if (pTry < 6 && uCnt >= 2) {
                    int d1 = uncov[rng.nextInt(uCnt)];
                    int d2 = uncov[rng.nextInt(uCnt)];
                    long opp1 = mutateS ? T[rng.nextInt(m)] : S[rng.nextInt(m)];
                    long opp2 = mutateS ? T[rng.nextInt(m)] : S[rng.nextInt(m)];
                    long lo = mutateS ? halfH + 1L : 1L;
                    long hi = mutateS ? H : halfH;
                    candVal = crtPairInRange(opp1 % d1, d1, opp2 % d2, d2, lo, hi, rng);
                } else if (pTry < 8) {
                    int d1 = uncov[rng.nextInt(uCnt)];
                    long opp = mutateS ? T[rng.nextInt(m)] : S[rng.nextInt(m)];
                    long mult = d1;
                    for (int k = 0; k < 4; k++) {
                        int dExtra = uncov[rng.nextInt(uCnt)];
                        long g = gcdLong(mult, dExtra);
                        long step = dExtra / g;
                        if (mult <= (halfH / 2) / step) mult *= step;
                    }
                    long lo = mutateS ? halfH + 1L : 1L;
                    long hi = mutateS ? H : halfH;
                    long x = opp % mult;
                    if (x < lo) x += ((lo - x + mult - 1) / mult) * mult;
                    if (x <= hi) candVal = x;
                }
                if (candVal <= 0 || candVal > H) {
                    candVal = mutateS
                            ? (halfH + 1L + randLongIn(rng, H - halfH))
                            : (1L + randLongIn(rng, halfH));
                }

                if (mutateS) S[idx] = candVal;
                else T[idx] = candVal;

                int score = sc.countCovered(S, T, focus);
                if (score > bestScore) {
                    bestScore = score;
                    bestVal = candVal;
                }
            }

            if (mutateS) S[idx] = bestVal;
            else T[idx] = bestVal;
            curScore = bestScore;
        }

        long ms = (System.nanoTime() - t0) / 1_000_000L;
        return certifyCandidate("F6-EvoST", S, T, H, ts, ms);
    }

    private static void refreshFocus(
            TargetSet ts, long[] S, long[] T, Scratch sc, int[] focus, Random rng) {
        int filled = 0;
        for (int i = 0; i < ts.upperAll.length && filled < focus.length / 2; i++) {
            int d = ts.upperAll[(int) (((long) i * 2654435761L) % ts.upperAll.length)];
            if (!sc.covers(S, T, d)) focus[filled++] = d;
        }
        while (filled < focus.length) {
            focus[filled++] = ts.upperAll[rng.nextInt(ts.upperAll.length)];
        }
    }

    // -------------------------------------------------------------------------
    // 7. Deterministic 64-Bit Primality & Safe Brent Pollard-Rho Factorization
    // -------------------------------------------------------------------------
    private static long addModSafe(long a, long b, long mod) {
        long d = mod - b;
        return (a >= d) ? (a - d) : (a + b);
    }

    private static long mulModSafe(long a, long b, long mod) {
        if (mod <= 3_000_000_000L) return ((a % mod) * (b % mod)) % mod;
        return BigInteger.valueOf(a).multiply(BigInteger.valueOf(b)).mod(BigInteger.valueOf(mod)).longValue();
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

    public static boolean isPrime64(long n) {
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
        if ((n & 1L) == 0) return 2L;
        for (int attempt = 0; attempt < 64; attempt++) {
            long y = 1L + randLongIn(rng, n - 1);
            long c = 1L + randLongIn(rng, n - 1);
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
                        if (diff == 0L) {
                            q = 0L;
                            break;
                        }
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

    private static long largestPrimeFactor(long nIn, Random rng) {
        long n = nIn;
        long maxPf = 1L;
        for (int i = 0; i < 168 && (long) SMALL_PRIMES[i] * SMALL_PRIMES[i] <= n; i++) {
            int p = SMALL_PRIMES[i];
            if (n % p == 0) {
                maxPf = p;
                while (n % p == 0) n /= p;
            }
        }
        if (n <= 1L) return maxPf;
        return Math.max(maxPf, largestPrimeFactorRec(n, rng));
    }

    private static long largestPrimeFactorRec(long n, Random rng) {
        if (n <= 1L) return 1L;
        if (isPrime64(n)) return n;
        long d = brentRho64(n, rng);
        return Math.max(largestPrimeFactorRec(d, rng), largestPrimeFactorRec(n / d, rng));
    }

    // -------------------------------------------------------------------------
    // 8. Utilities & Startup Self-Checks
    // -------------------------------------------------------------------------
    private static long gcdLong(long a, long b) {
        while (b != 0) { long t = a % b; a = b; b = t; }
        return a;
    }

    private static long powExactLong(long base, int exp) {
        long res = 1L;
        for (int i = 0; i < exp; i++) res = Math.multiplyExact(res, base);
        return res;
    }

    private static long nthRootFloorLong(long n, int k) {
        long r = Math.max(1L, (long) Math.floor(Math.pow(n, 1.0 / k)));
        while (true) {
            try {
                if (powExactLong(r + 1, k) <= n) r++;
                else break;
            } catch (ArithmeticException e) { break; }
        }
        while (r > 1) {
            try {
                if (powExactLong(r, k) > n) r--;
                else break;
            } catch (ArithmeticException e) { r--; }
        }
        return r;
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
        Random rng = new Random(123456L);
        long[] S = new long[15];
        long[] T = new long[15];
        for (int i = 0; i < 15; i++) {
            T[i] = 1 + rng.nextInt(500);
            S[i] = 501 + rng.nextInt(500);
        }
        Scratch sc = new Scratch(1000);
        for (int d = 1; d <= 1000; d++) {
            boolean brute = false;
            outer:
            for (long s : S) for (long t : T) if (s > t && (s - t) % d == 0) { brute = true; break outer; }
            if (sc.covers(S, T, d) != brute) throw new AssertionError("Scratch coverage mismatch at d=" + d);
        }
        if (!isPrime64(999_999_999_989L) || isPrime64(1_000_000_007L * 1_000_000_009L)) {
            throw new AssertionError("Miller-Rabin 64-bit check failed");
        }
        // Explicitly test brentRho64 on a prime square and a 54-bit balanced semiprime
        if (largestPrimeFactor(10007L * 10007L, rng) != 10007L) {
            throw new AssertionError("brentRho64 failed on prime square");
        }
        long p27 = BigInteger.probablePrime(27, rng).longValueExact();
        long q27 = BigInteger.probablePrime(27, rng).longValueExact();
        if (largestPrimeFactor(p27 * q27, rng) != Math.max(p27, q27)) {
            throw new AssertionError("brentRho64 failed on 54-bit semiprime");
        }
        System.out.println("Fast O(|S|+|T|) verifier, Miller-Rabin-64, & safe Brent-rho (prime square + 54-bit N) [PASS]\n");
        System.out.flush();
    }

    private static void printRow(AuditReport r) {
        System.out.printf("  %-14s | %3dx%-3d | %6.2f%% | %6.2f%% | %6.2f%% |  %5s  | %6.2f%% | %3db | %4d ms%n",
                r.family(), r.sizeS(), r.sizeT(),
                r.fullCovPct(), r.primeCovPct(), r.hardSpCovPct(),
                r.firstUncovered() == -1 ? "NONE" : Integer.toString(r.firstUncovered()),
                r.smoothDiffPct(), r.maxPrimeFacBits(), r.ms());
        System.out.flush();
    }

    private static void runSuite(int n, double multC, double multc, int trials) {
        TargetSet ts = new TargetSet(n);
        double n13 = exactCubeOrCbrt(n);
        int m = Math.max(4, (int) Math.floor(multC * n13));
        long H = Math.min(Long.MAX_VALUE / 4, (long) Math.floor(Math.exp(multc * n13)));
        int hBits = 64 - Long.numberOfLeadingZeros(H);
        double chebRatio = (m * m * Math.log(H)) / ts.psiN;

        System.out.printf("=== n = %d (m = %d, H = %d [%db], Chebyshev (m^2 ln H)/psi(n) = %.2fx, C=%.2f, c=%.2f) ===%n",
                n, m, H, hBits, chebRatio, multC, multc);
        System.out.println("  (Note: U0-GreedyA is an unconstrained |A|=m^2 upper bound, not an (S,T) difference cover)");
        System.out.println("  Family         |  |S|x|T| | FullCov | PrimCov | HardSP  | 1stMiss | nSmooth | MaxP |   ms");
        System.out.println("  ---------------+----------+---------+---------+---------+---------+---------+------+-------");
        System.out.flush();

        printRow(runUnstructuredGreedyA(ts, m * m, H));
        printRow(searchGapFamily("F1-Rank1-AP",  1, ts, m, H, trials, 20261216L + n));
        printRow(searchGapFamily("F2-Rank2-GAP", 2, ts, m, H, trials, 20261217L + n));
        printRow(searchGapFamily("F3-Rank3-GAP", 3, ts, m, H, trials, 20261218L + n));
        printRow(searchGapFamily("F4-Rank4-GAP", 4, ts, m, H, trials, 20261219L + n));
        printRow(searchCyclotomicPowers(ts, m, H, trials, 20261220L + n));
        printRow(runUnconstrainedEvoST(ts, m, H, 20261221L + n));
        System.out.println();
        System.out.flush();
    }

    public static void main(String[] args) {
        runSelfChecks();

        System.out.println("### AUDIT 1: Head-to-Head Family Comparison at Critical (1/3, 1/3) & Relaxed (1.5, 1.5) ###\n");
        runSuite(1024,  1.0, 1.0, 4000);
        runSuite(4096,  1.0, 1.0, 4000);
        runSuite(4096,  1.5, 1.5, 4000);
        runSuite(16384, 1.0, 1.0, 2000);
        runSuite(16384, 1.5, 1.5, 2000);

        System.out.println("### AUDIT 2: Exact Budget Phase-Transition Sweep at n = 4096 ###\n");
        double[][] budgets = {
                {1.25, 1.25},
                {2.00, 1.50},
                {1.50, 2.00},
                {2.00, 2.00}
        };
        for (double[] bc : budgets) {
            runSuite(4096, bc[0], bc[1], 3000);
        }
    }

    private static double exactCubeOrCbrt(int n) {
        long r = Math.round(Math.cbrt(n));
        while ((r + 1) * (r + 1) * (r + 1) <= n) r++;
        while (r * r * r > n) r--;
        return (r * r * r == n) ? (double) r : Math.cbrt(n);
    }

}
