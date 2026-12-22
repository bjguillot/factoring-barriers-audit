import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.stream.IntStream;

/**
 * MulderHittmeirLab (JDK 21+, tested on JDK 27)
 *
 * Days 3-5 prototype for the Mulder-Hittmeir (Dec 11, 2026) N^{1/6} deterministic
 * factoring mechanism:
 *   1. Self-tests: Binary exponentiation product tree & monic subproduct-tree FME.
 *   2. Exp 1: End-to-end exact N^{1/6} product-tree + Hensel mod m^2 + FME factoring
 *             on balanced 28-to-40-bit semiprimes.
 *   3. Exp 2: Parallel Conjecture 2.1 stress test (64, 80, 96, 112-bit semiprimes)
 *             measuring exact prime, composite, and r=2 square-divisor pair counts.
 */
public final class MulderHittmeirLab {

    private static final BigInteger ZERO  = BigInteger.ZERO;
    private static final BigInteger ONE   = BigInteger.ONE;
    private static final BigInteger TWO   = BigInteger.TWO;
    private static final BigInteger FOUR  = BigInteger.valueOf(4);
    private static final int[] SMALL_PRIMES = sievePrimes(1000);

    // -------------------------------------------------------------------------
    // 1. Binary Exponentiation Product Tree: beta_i = alpha^(M / mods[i]) mod N
    // -------------------------------------------------------------------------
    public record ProductTreePowers(BigInteger gamma, BigInteger[] betas) {}

    public static ProductTreePowers computeCofactorPowers(
            BigInteger alpha, BigInteger[] mods, BigInteger N) {
        int n = mods.length;
        if (n == 0) return new ProductTreePowers(alpha.mod(N), new BigInteger[0]);
        if (n == 1) {
            return new ProductTreePowers(alpha.modPow(mods[0], N), new BigInteger[]{alpha.mod(N)});
        }
        BigInteger[] prodTree = new BigInteger[4 * n];
        buildProdTree(prodTree, 1, 0, n - 1, mods);

        BigInteger[] betas = new BigInteger[n];
        fillCofactorPowers(prodTree, 1, 0, n - 1, alpha.mod(N), N, betas);
        BigInteger gamma = alpha.modPow(prodTree[1], N);
        return new ProductTreePowers(gamma, betas);
    }

    private static void buildProdTree(
            BigInteger[] tree, int node, int l, int r, BigInteger[] mods) {
        if (l == r) {
            tree[node] = mods[l];
            return;
        }
        int mid = (l + r) >>> 1;
        buildProdTree(tree, node << 1, l, mid, mods);
        buildProdTree(tree, (node << 1) | 1, mid + 1, r, mods);
        tree[node] = tree[node << 1].multiply(tree[(node << 1) | 1]);
    }

    private static void fillCofactorPowers(
            BigInteger[] tree, int node, int l, int r,
            BigInteger curBase, BigInteger N, BigInteger[] out) {
        if (l == r) {
            out[l] = curBase;
            return;
        }
        int mid = (l + r) >>> 1;
        BigInteger leftBase  = curBase.modPow(tree[(node << 1) | 1], N);
        BigInteger rightBase = curBase.modPow(tree[node << 1], N);
        fillCofactorPowers(tree, node << 1, l, mid, leftBase, N, out);
        fillCofactorPowers(tree, (node << 1) | 1, mid + 1, r, rightBase, N, out);
    }

    // -------------------------------------------------------------------------
    // 2. Monic Subproduct-Tree Multipoint Evaluation over Z / N Z
    // -------------------------------------------------------------------------
    private static BigInteger[] polyMulMod(BigInteger[] a, BigInteger[] b, BigInteger N) {
        BigInteger[] out = new BigInteger[a.length + b.length - 1];
        Arrays.fill(out, ZERO);
        for (int i = 0; i < a.length; i++) {
            BigInteger ai = a[i];
            if (ai.signum() == 0) continue;
            for (int j = 0; j < b.length; j++) {
                BigInteger bj = b[j];
                if (bj.signum() == 0) continue;
                out[i + j] = out[i + j].add(ai.multiply(bj));
            }
        }
        for (int i = 0; i < out.length; i++) out[i] = out[i].mod(N);
        return trimPoly(out);
    }

    private static BigInteger[] polyRemMonic(BigInteger[] a, BigInteger[] mod, BigInteger N) {
        int dm = mod.length - 1;
        if (a.length - 1 < dm) return a;
        BigInteger[] rem = a.clone();
        for (int i = rem.length - 1; i >= dm; i--) {
            BigInteger c = rem[i].mod(N);
            rem[i] = ZERO;
            if (c.signum() == 0) continue;
            for (int j = 0; j < dm; j++) {
                if (mod[j].signum() != 0) {
                    rem[i - dm + j] = rem[i - dm + j].subtract(c.multiply(mod[j])).mod(N);
                }
            }
        }
        BigInteger[] res = Arrays.copyOf(rem, dm);
        for (int i = 0; i < dm; i++) res[i] = res[i].mod(N);
        return trimPoly(res);
    }

    private static BigInteger[] trimPoly(BigInteger[] p) {
        int d = p.length - 1;
        while (d > 0 && p[d].signum() == 0) d--;
        return (d == p.length - 1) ? p : Arrays.copyOf(p, d + 1);
    }

    private static BigInteger[] buildMonicRootProduct(BigInteger[] roots, int l, int r, BigInteger N) {
        if (l == r) {
            return new BigInteger[]{N.subtract(roots[l].mod(N)).mod(N), ONE};
        }
        int mid = (l + r) >>> 1;
        return polyMulMod(
                buildMonicRootProduct(roots, l, mid, N),
                buildMonicRootProduct(roots, mid + 1, r, N),
                N);
    }

    private static void buildEvalTree(
            BigInteger[][] tree, int node, int l, int r, BigInteger[] pts, BigInteger N) {
        if (l == r) {
            tree[node] = new BigInteger[]{N.subtract(pts[l].mod(N)).mod(N), ONE};
            return;
        }
        int mid = (l + r) >>> 1;
        buildEvalTree(tree, node << 1, l, mid, pts, N);
        buildEvalTree(tree, (node << 1) | 1, mid + 1, r, pts, N);
        tree[node] = polyMulMod(tree[node << 1], tree[(node << 1) | 1], N);
    }

    private static void evalTreeDown(
            BigInteger[][] tree, int node, int l, int r,
            BigInteger[] poly, BigInteger N, BigInteger[] out) {
        BigInteger[] rem = polyRemMonic(poly, tree[node], N);
        if (l == r) {
            out[l] = rem[0];
            return;
        }
        int mid = (l + r) >>> 1;
        evalTreeDown(tree, node << 1, l, mid, rem, N, out);
        evalTreeDown(tree, (node << 1) | 1, mid + 1, r, rem, N, out);
    }

    /** Evaluates F(X) = prod_k (X - babySteps[k]) at all giantSteps[j] mod N. */
    public static BigInteger[] evalMultipointModN(
            BigInteger[] babySteps, BigInteger[] giantSteps, BigInteger N) {
        if (giantSteps.length == 0 || babySteps.length == 0) return new BigInteger[0];
        BigInteger[] F = buildMonicRootProduct(babySteps, 0, babySteps.length - 1, N);
        BigInteger[][] evalTree = new BigInteger[4 * giantSteps.length][];
        buildEvalTree(evalTree, 1, 0, giantSteps.length - 1, giantSteps, N);
        BigInteger[] out = new BigInteger[giantSteps.length];
        evalTreeDown(evalTree, 1, 0, giantSteps.length - 1, F, N, out);
        return out;
    }

    // -------------------------------------------------------------------------
    // 3. Tonelli-Shanks + Hensel Lift for c^2 == rhs (mod m^2)
    // -------------------------------------------------------------------------
    private static BigInteger sqrtModPrime(BigInteger aIn, BigInteger p) {
        BigInteger a = aIn.mod(p);
        if (a.signum() == 0) return ZERO;
        BigInteger pm1 = p.subtract(ONE);
        if (!a.modPow(pm1.shiftRight(1), p).equals(ONE)) return null;
        if (p.testBit(1)) return a.modPow(p.add(ONE).shiftRight(2), p);

        int S = pm1.getLowestSetBit();
        BigInteger Q = pm1.shiftRight(S);
        BigInteger z = TWO;
        while (!z.modPow(pm1.shiftRight(1), p).equals(pm1)) z = z.add(ONE);

        int M = S;
        BigInteger c = z.modPow(Q, p);
        BigInteger t = a.modPow(Q, p);
        BigInteger R = a.modPow(Q.add(ONE).shiftRight(1), p);
        while (!t.equals(ONE)) {
            int i = 1;
            BigInteger tt = t.multiply(t).mod(p);
            while (!tt.equals(ONE)) { tt = tt.multiply(tt).mod(p); i++; }
            BigInteger b = c.modPow(ONE.shiftLeft(M - i - 1), p);
            M = i;
            c = b.multiply(b).mod(p);
            t = t.multiply(c).mod(p);
            R = R.multiply(b).mod(p);
        }
        return R;
    }

    /** Returns both square roots of rhs mod m^2 for odd prime m with m nmid rhs, or null. */
    private static BigInteger[] sqrtModPrimeSquare(BigInteger rhs, BigInteger m) {
        BigInteger r0 = sqrtModPrime(rhs, m);
        if (r0 == null || r0.signum() == 0) return null;
        BigInteger mSq = m.multiply(m);
        BigInteger q = divideExact(rhs.subtract(r0.multiply(r0)), m);
        BigInteger inv2r0 = r0.shiftLeft(1).mod(m).modInverse(m);
        BigInteger t = q.multiply(inv2r0).mod(m);
        BigInteger r = r0.add(t.multiply(m)).mod(mSq);
        if (!r.multiply(r).mod(mSq).equals(rhs.mod(mSq))) {
            throw new AssertionError("Hensel lift mod m^2 failed");
        }
        return new BigInteger[]{r, mSq.subtract(r)};
    }

    // -------------------------------------------------------------------------
    // 4. Experiment 1: Exact End-to-End Mulder-Hittmeir N^{1/6} Prototype
    // -------------------------------------------------------------------------
    public record FactorRunReport(
            BigInteger factor,
            int pairsTried,
            int hitA,
            int hitB,
            int numPrimesI,
            int numBabySteps,
            String hitChannel,
            long ms
    ) {}

    public static FactorRunReport factorMulderHittmeir(BigInteger N) {
        long t0 = System.nanoTime();
        BigInteger sqrtN = N.sqrt();
        // For balanced semiprime (p, q same bit-length k), p in [sqrt(N/2), sqrt(N)], q in [sqrt(N), sqrt(2N)]
        BigInteger q0 = N.shiftLeft(1).sqrt().add(ONE);
        int L = Math.max(5, nthRootFloor(q0, 3).intValueExact());
        int U = 2 * L;

        int[] intervalPrimes = primesInInterval(L, U);
        for (int p : intervalPrimes) {
            BigInteger g = N.gcd(BigInteger.valueOf(p));
            if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) {
                return new FactorRunReport(g, 0, 0, 0, intervalPrimes.length, 0, "trial-I",
                        (System.nanoTime() - t0) / 1_000_000L);
            }
        }

        // Sweep coprime pairs (a, b) ordered by a + b
        int pairsTried = 0;
        for (int sum = 2; sum <= 200; sum++) {
            for (int a = 1; a < sum; a++) {
                int b = sum - a;
                if (gcdInt(a, b) != 1) continue;
                pairsTried++;

                BigInteger ba = BigInteger.valueOf(a);
                BigInteger bb = BigInteger.valueOf(b);
                BigInteger fourAbN = FOUR.multiply(ba).multiply(bb).multiply(N);

                // Tight balanced bounds: S = a*p + b*q in [2*sqrt(abN), max(a*sqrt(N)+b*q0, a*q0+b*sqrt(N))]
                BigInteger sMin = fourAbN.sqrt();
                if (sMin.multiply(sMin).compareTo(fourAbN) < 0) sMin = sMin.add(ONE);
                BigInteger pLo = N.shiftRight(1).sqrt();
                BigInteger sMax = ba.multiply(sqrtN).add(bb.multiply(q0))
                        .max(ba.multiply(q0).add(bb.multiply(sqrtN)))
                        .max(ba.multiply(pLo).add(bb.multiply(q0)));

                BigInteger lSq = BigInteger.valueOf((long) L * L);
                int K = sMax.subtract(sMin).divide(lSq).intValueExact() + 1;

                // Filter primes in I where 4abN is a quadratic residue mod m
                List<BigInteger> activeM = new ArrayList<>();
                List<BigInteger[]> activeRoots = new ArrayList<>();
                for (int mInt : intervalPrimes) {
                    if (a % mInt == 0 || b % mInt == 0) continue;
                    BigInteger m = BigInteger.valueOf(mInt);
                    BigInteger[] rts = sqrtModPrimeSquare(fourAbN, m);
                    if (rts != null) {
                        activeM.add(m);
                        activeRoots.add(rts);
                    }
                }
                if (activeM.isEmpty()) continue;

                BigInteger[] mods = new BigInteger[activeM.size()];
                for (int i = 0; i < mods.length; i++) mods[i] = activeM.get(i).multiply(activeM.get(i));

                // Choose base alpha with gamma = alpha^M != 1 mod N
                BigInteger alpha = TWO;
                ProductTreePowers ptp = null;
                for (int tries = 0; tries < 20; tries++) {
                    if (alpha.gcd(N).equals(ONE)) {
                        ptp = computeCofactorPowers(alpha, mods, N);
                        if (!ptp.gamma().equals(ONE)) break;
                    }
                    alpha = alpha.add(ONE);
                }
                if (ptp == null || ptp.gamma().equals(ONE)) continue;

                // Baby steps B[k] = gamma^k mod N for k = 0..K
                BigInteger[] babySteps = new BigInteger[K + 1];
                Map<BigInteger, Integer> babyMap = new HashMap<>(2 * (K + 1));
                babySteps[0] = ONE;
                babyMap.put(ONE, 0);
                for (int k = 1; k <= K; k++) {
                    babySteps[k] = babySteps[k - 1].multiply(ptp.gamma()).mod(N);
                    babyMap.putIfAbsent(babySteps[k], k);
                }

                // Giant steps G_{m, cTilde} = beta_m^(a*N + b - cTilde) mod N
                BigInteger expBase = ba.multiply(N).add(bb);
                List<BigInteger> giantList = new ArrayList<>(2 * mods.length);

                for (int i = 0; i < mods.length; i++) {
                    BigInteger mSq = mods[i];
                    BigInteger beta = ptp.betas()[i];
                    for (BigInteger c0 : activeRoots.get(i)) {
                        BigInteger cTilde = shiftIntoMinRange(c0, mSq, sMin);
                        BigInteger exp = expBase.subtract(cTilde);
                        BigInteger gVal = (exp.signum() >= 0)
                                ? beta.modPow(exp, N)
                                : beta.modInverse(N).modPow(exp.negate(), N);

                        // Direct mod-N collision check (catches a = b = 1 immediately!)
                        Integer hitK = babyMap.get(gVal);
                        if (hitK != null) {
                            BigInteger candS = cTilde.add(BigInteger.valueOf(hitK).multiply(mSq));
                            BigInteger f = extractFactorFromSum(candS, ba, bb, N);
                            if (f != null) {
                                return new FactorRunReport(f, pairsTried, a, b, mods.length, K + 1,
                                        "direct-modN", (System.nanoTime() - t0) / 1_000_000L);
                            }
                            continue; // Filter exact mod-N spurious collisions (Line 31)
                        }
                        giantList.add(gVal);
                    }
                }

                if (giantList.isEmpty()) continue;
                BigInteger[] giantSteps = giantList.toArray(new BigInteger[0]);
                BigInteger[] evals = evalMultipointModN(babySteps, giantSteps, N);

                for (BigInteger ev : evals) {
                    BigInteger g = ev.gcd(N);
                    if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) {
                        return new FactorRunReport(g, pairsTried, a, b, mods.length, K + 1,
                                "FME-gcd", (System.nanoTime() - t0) / 1_000_000L);
                    }
                }
            }
        }
        return null;
    }

    private static BigInteger shiftIntoMinRange(BigInteger c0, BigInteger mSq, BigInteger sMin) {
        if (c0.compareTo(sMin) >= 0) return c0;
        BigInteger diff = sMin.subtract(c0);
        BigInteger[] qr = diff.divideAndRemainder(mSq);
        BigInteger steps = (qr[1].signum() == 0) ? qr[0] : qr[0].add(ONE);
        return c0.add(steps.multiply(mSq));
    }

    private static BigInteger extractFactorFromSum(
            BigInteger S, BigInteger a, BigInteger b, BigInteger N) {
        if (S.signum() <= 0) return null;
        BigInteger fourAbN = a.multiply(b).shiftLeft(2).multiply(N);
        BigInteger D = S.multiply(S).subtract(fourAbN);
        if (D.signum() < 0) return null;
        BigInteger r = D.sqrt();
        if (!r.multiply(r).equals(D)) return null;

        BigInteger[] roots = {S.add(r), S.subtract(r)};
        for (BigInteger twoU : roots) {
            if (twoU.signum() <= 0 || twoU.testBit(0)) continue;
            BigInteger u = twoU.shiftRight(1);
            for (BigInteger div : new BigInteger[]{a, b}) {
                BigInteger[] qr = u.divideAndRemainder(div);
                if (qr[1].signum() == 0) {
                    BigInteger cand = qr[0];
                    if (cand.compareTo(BigInteger.ONE) > 0 && cand.compareTo(N) < 0
                            && N.remainder(cand).signum() == 0) {
                        return cand;
                    }
                }
            }
            BigInteger g = u.gcd(N);
            if (g.compareTo(BigInteger.ONE) > 0 && g.compareTo(N) < 0) return g;
        }
        return null;
    }

    // -------------------------------------------------------------------------
    // 5. Experiment 2: Fast Exact Factorization & Conjecture 2.1 Stress Test
    // -------------------------------------------------------------------------
    private static List<BigInteger> factorComplete(BigInteger nIn, Random rng) {
        List<BigInteger> out = new ArrayList<>();
        BigInteger n = nIn.abs();
        if (n.compareTo(ONE) <= 0) return out;
        for (int p : SMALL_PRIMES) {
            BigInteger pBig = BigInteger.valueOf(p);
            BigInteger[] qr = n.divideAndRemainder(pBig);
            while (qr[1].signum() == 0) {
                out.add(pBig);
                n = qr[0];
                qr = n.divideAndRemainder(pBig);
            }
            if (pBig.multiply(pBig).compareTo(n) > 0) break;
        }
        if (n.compareTo(ONE) > 0) factorRec(n, rng, out);
        Collections.sort(out);
        return out;
    }

    private static void factorRec(BigInteger n, Random rng, List<BigInteger> out) {
        if (n.equals(ONE)) return;
        if (n.isProbablePrime(25)) {
            out.add(n);
            return;
        }
        BigInteger d = brentPollardRho(n, rng);
        factorRec(d, rng, out);
        factorRec(n.divide(d), rng, out);
    }

    private static BigInteger brentPollardRho(BigInteger n, Random rng) {
        if (!n.testBit(0)) return TWO;
        while (true) {
            BigInteger y = new BigInteger(n.bitLength(), rng).mod(n.subtract(ONE)).add(ONE);
            BigInteger c = new BigInteger(n.bitLength(), rng).mod(n.subtract(ONE)).add(ONE);
            BigInteger g = ONE, q = ONE, r = ONE;
            BigInteger x = y, ys = y;
            final int mBatch = 64;

            while (g.equals(ONE) && r.bitLength() <= 24) {
                x = y;
                for (long i = 0; i < r.longValueExact(); i++) {
                    y = y.multiply(y).add(c).mod(n);
                }
                long k = 0;
                long rLong = r.longValue();
                while (k < rLong && g.equals(ONE)) {
                    ys = y;
                    long lim = Math.min(mBatch, rLong - k);
                    for (long i = 0; i < lim; i++) {
                        y = y.multiply(y).add(c).mod(n);
                        q = q.multiply(x.subtract(y).abs()).mod(n);
                    }
                    g = q.gcd(n);
                    k += mBatch;
                }
                r = r.shiftLeft(1);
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

    private static boolean hasPrimeInRange(List<BigInteger> factors, BigInteger lo, BigInteger hi) {
        for (BigInteger f : factors) {
            if (f.compareTo(lo) >= 0 && f.compareTo(hi) <= 0) return true;
        }
        return false;
    }

    private static boolean hasSquarePrimeInRange(List<BigInteger> factors, BigInteger lo, BigInteger hi) {
        for (int i = 0; i + 1 < factors.size(); i++) {
            BigInteger f = factors.get(i);
            if (f.equals(factors.get(i + 1)) && f.compareTo(lo) >= 0 && f.compareTo(hi) <= 0) {
                return true;
            }
        }
        return false;
    }

    private static boolean hasAnyDivisorInRange(List<BigInteger> factors, BigInteger lo, BigInteger hi) {
        List<BigInteger> primes = new ArrayList<>();
        List<Integer> exps = new ArrayList<>();
        for (BigInteger f : factors) {
            if (!primes.isEmpty() && primes.get(primes.size() - 1).equals(f)) {
                exps.set(exps.size() - 1, exps.get(exps.size() - 1) + 1);
            } else {
                primes.add(f);
                exps.add(1);
            }
        }
        int m = primes.size();
        BigInteger[] suffixMax = new BigInteger[m + 1];
        suffixMax[m] = ONE;
        for (int i = m - 1; i >= 0; i--) {
            suffixMax[i] = suffixMax[i + 1].multiply(primes.get(i).pow(exps.get(i)));
        }
        return dfsDivisor(primes, exps, suffixMax, 0, ONE, lo, hi);
    }

    private static boolean dfsDivisor(
            List<BigInteger> primes, List<Integer> exps, BigInteger[] suffixMax,
            int idx, BigInteger cur, BigInteger lo, BigInteger hi) {
        if (cur.compareTo(hi) > 0) return false;
        if (cur.compareTo(lo) >= 0) return true;
        if (idx == primes.size()) return false;
        if (cur.multiply(suffixMax[idx]).compareTo(lo) < 0) return false;

        BigInteger p = primes.get(idx);
        int e = exps.get(idx);
        BigInteger prod = cur;
        for (int k = 0; k <= e; k++) {
            if (dfsDivisor(primes, exps, suffixMax, idx + 1, prod, lo, hi)) return true;
            if (k < e) prod = prod.multiply(p);
        }
        return false;
    }

    private static void runConjecture21StressTest(int totalBits, int numSemiprimes, int maxPairs) {
        long t0 = System.nanoTime();
        int[][] pairCounts = IntStream.range(0, numSemiprimes).parallel().mapToObj(idx -> {
            Random rng = new Random(20261216L + totalBits * 10007L + idx * 7919L);
            BigInteger[] npq = generateBalancedPair(totalBits, rng);
            BigInteger p = npq[1], q = npq[2];

            BigInteger L1 = nthRootFloor(q, 3);
            BigInteger U1 = L1.shiftLeft(1);
            BigInteger L2 = nthRootFloor(q, 5);
            BigInteger U2 = L2.shiftLeft(1);

            int firstPrime = -1, firstAny = -1, firstSquareR2 = -1;
            int pairIdx = 0;
            outer:
            for (int sum = 2; sum <= 400; sum++) {
                for (int a = 1; a < sum; a++) {
                    int b = sum - a;
                    if (gcdInt(a, b) != 1) continue;
                    pairIdx++;
                    if (pairIdx > maxPairs) break outer;

                    BigInteger X = p.multiply(BigInteger.valueOf(a))
                            .subtract(q.multiply(BigInteger.valueOf(b))).abs();
                    if (X.signum() == 0) continue;

                    List<BigInteger> facs = factorComplete(X, rng);
                    if (firstPrime == -1 && hasPrimeInRange(facs, L1, U1)) firstPrime = pairIdx;
                    if (firstAny == -1 && hasAnyDivisorInRange(facs, L1, U1)) firstAny = pairIdx;
                    if (firstSquareR2 == -1 && hasSquarePrimeInRange(facs, L2, U2)) firstSquareR2 = pairIdx;

                    if (firstPrime != -1 && firstAny != -1 && firstSquareR2 != -1) break outer;
                }
            }
            return new int[]{firstPrime, firstAny, firstSquareR2};
        }).toArray(int[][]::new);
        long ms = (System.nanoTime() - t0) / 1_000_000L;

        int[] pArr = new int[numSemiprimes];
        int[] cArr = new int[numSemiprimes];
        int sqHits = 0;
        int pHits = 0, cHits = 0;
        double sumP = 0, sumC = 0;

        for (int i = 0; i < numSemiprimes; i++) {
            int fp = pairCounts[i][0];
            int fc = pairCounts[i][1];
            int fs = pairCounts[i][2];
            if (fp != -1) { pArr[pHits++] = fp; sumP += fp; }
            if (fc != -1) { cArr[cHits++] = fc; sumC += fc; }
            if (fs != -1) sqHits++;
        }
        Arrays.sort(pArr, 0, pHits);
        Arrays.sort(cArr, 0, cHits);

        double pntTheory = Math.log(Math.pow(2.0, totalBits / 2.0)) / (3.0 * Math.log(2.0));
        int p95 = (pHits > 0) ? pArr[(int) (0.95 * (pHits - 1))] : -1;
        int c95 = (cHits > 0) ? cArr[(int) (0.95 * (cHits - 1))] : -1;
        int pMax = (pHits > 0) ? pArr[pHits - 1] : -1;
        int cMax = (cHits > 0) ? cArr[cHits - 1] : -1;

        System.out.printf("  %3d-bit (%2d N, %4d ms): PRIME avg=%5.1f (PNT ~%4.1f, p95=%3d, max=%3d, hit=%d/%d) "
                        + "| ANY avg=%4.1f (p95=%2d, max=%2d) | r=2 sqHit=%2d/%d%n",
                totalBits, numSemiprimes, ms,
                pHits > 0 ? sumP / pHits : -1, pntTheory, p95, pMax, pHits, numSemiprimes,
                cHits > 0 ? sumC / cHits : -1, c95, cMax, sqHits, numSemiprimes);
    }

    // -------------------------------------------------------------------------
    // 6. Utilities & Startup Self-Tests
    // -------------------------------------------------------------------------
    private static BigInteger[] generateBalancedPair(int totalBits, Random rng) {
        if (totalBits < 4 || (totalBits & 1) != 0) {
            throw new IllegalArgumentException("totalBits must be even and >= 4: " + totalBits);
        }
        int half = totalBits / 2;
        while (true) {
            BigInteger p = BigInteger.probablePrime(half, rng);
            BigInteger q = BigInteger.probablePrime(half, rng);
            if (p.equals(q)) continue;
            if (p.compareTo(q) > 0) { BigInteger t = p; p = q; q = t; }
            BigInteger N = p.multiply(q);
            if (N.bitLength() == totalBits) return new BigInteger[]{N, p, q};
        }
    }

    private static int[] primesInInterval(int lo, int hi) {
        boolean[] comp = new boolean[hi + 1];
        for (int i = 2; (long) i * i <= hi; i++) {
            if (!comp[i]) for (int j = i * i; j <= hi; j += i) comp[j] = true;
        }
        List<Integer> out = new ArrayList<>();
        for (int i = Math.max(3, lo); i <= hi; i++) if (!comp[i]) out.add(i);
        return out.stream().mapToInt(Integer::intValue).toArray();
    }

    private static int[] sievePrimes(int limit) {
        boolean[] comp = new boolean[limit + 1];
        List<Integer> out = new ArrayList<>();
        for (int i = 2; i <= limit; i++) {
            if (!comp[i]) {
                out.add(i);
                if ((long) i * i <= limit) for (int j = i * i; j <= limit; j += i) comp[j] = true;
            }
        }
        return out.stream().mapToInt(Integer::intValue).toArray();
    }

    private static BigInteger divideExact(BigInteger num, BigInteger den) {
        BigInteger[] qr = num.divideAndRemainder(den);
        if (qr[1].signum() != 0) throw new AssertionError("Exact division failed");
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

    private static int gcdInt(int a, int b) {
        while (b != 0) { int t = a % b; a = b; b = t; }
        return a;
    }

    private static void verifyCoreEngines() {
        BigInteger N = BigInteger.valueOf(104729L * 104743L);
        BigInteger[] mods = {
                BigInteger.valueOf(25), BigInteger.valueOf(49),
                BigInteger.valueOf(121), BigInteger.valueOf(169), BigInteger.valueOf(289)
        };
        BigInteger M = ONE;
        for (BigInteger m : mods) M = M.multiply(m);
        ProductTreePowers ptp = computeCofactorPowers(BigInteger.valueOf(7), mods, N);
        if (!ptp.gamma().equals(BigInteger.valueOf(7).modPow(M, N))) {
            throw new AssertionError("Product tree gamma mismatch");
        }
        for (int i = 0; i < mods.length; i++) {
            BigInteger exp = BigInteger.valueOf(7).modPow(M.divide(mods[i]), N);
            if (!ptp.betas()[i].equals(exp)) throw new AssertionError("Product tree beta mismatch");
        }

        // Verify monic subproduct-tree multipoint evaluation against direct product
        Random rng = new Random(42L);
        BigInteger[] B = new BigInteger[25];
        BigInteger[] G = new BigInteger[19];
        for (int i = 0; i < B.length; i++) B[i] = new BigInteger(32, rng).mod(N);
        for (int i = 0; i < G.length; i++) G[i] = new BigInteger(32, rng).mod(N);
        BigInteger[] ev = evalMultipointModN(B, G, N);
        for (int j = 0; j < G.length; j++) {
            BigInteger direct = ONE;
            for (BigInteger b : B) direct = direct.multiply(G[j].subtract(b)).mod(N);
            if (!ev[j].equals(direct)) throw new AssertionError("Multipoint FME mismatch at " + j);
        }
        System.out.println("Product-tree cofactor powers & monic subproduct-tree FME self-check [PASS]\n");
    }

    public static void main(String[] args) {
        verifyCoreEngines();

        System.out.println("=== EXP 1: Blind N-Derived Proxy-Interval Correctness Check (28-to-40-bit toy scale; not asymptotic N^{1/6}) ===");
        System.out.println("  Bits |        N        | Pairs | Hit (a,b) | |I_QR| |  K+1  |  Channel    | ms   | Check");
        System.out.println("  -----+-----------------+-------+-----------+--------+-------+-------------+------+------");
        Random rng = new Random(20261216L);
        int[] testBits = {28, 30, 32, 34, 36, 38, 40};
        for (int bits : testBits) {
            BigInteger[] npq = generateBalancedPair(bits, rng);
            BigInteger N = npq[0];
            FactorRunReport rep = factorMulderHittmeir(N);
            boolean ok = rep != null
                    && rep.factor().compareTo(ONE) > 0
                    && rep.factor().compareTo(N) < 0
                    && N.mod(rep.factor()).signum() == 0;
            System.out.printf("   %2d  | %15s |  %3d  | (%2d, %2d)  |  %4d  | %5d | %-11s | %4d | [%s]%n",
                    bits, N.toString(),
                    rep != null ? rep.pairsTried() : -1,
                    rep != null ? rep.hitA() : -1,
                    rep != null ? rep.hitB() : -1,
                    rep != null ? rep.numPrimesI() : -1,
                    rep != null ? rep.numBabySteps() : -1,
                    rep != null ? rep.hitChannel() : "FAIL",
                    rep != null ? rep.ms() : -1,
                    ok ? "PASS" : "FAIL");
            if (!ok) throw new AssertionError("Failed to factor " + bits + "-bit N=" + N);
        }


        System.out.println("\n=== EXP 1B (Candidate B): Extended Blind Mulder-Hittmeir Factoring (40-to-72-bit, 3 N/size) ===");
        System.out.println("  (Zero oracle; polylog factors and heavy pair-count tails dominate at 40-72b -- correctness/scalability only)");
        System.out.println("  Bits | Solved | Pairs (min-max) | |I_QR| (min-max) | Baby K+1 (min-max) | FME/ModN | Avg ms | Check");
        System.out.println("  -----+--------+-----------------+------------------+--------------------+----------+--------+-------");
        for (int bits : new int[]{40, 48, 56, 64, 72}) {
            int minP = Integer.MAX_VALUE, maxP = 0;
            int minI = Integer.MAX_VALUE, maxI = 0;
            int minK = Integer.MAX_VALUE, maxK = 0;
            int fmeCnt = 0, modNCnt = 0;
            long sumMs = 0L;
            int trials = 3;
            for (int idx = 0; idx < trials; idx++) {
                Random erng = new Random(20261218L + bits * 10007L + idx * 7919L);
                BigInteger[] npq = generateBalancedPair(bits, erng);
                BigInteger N = npq[0];
                FactorRunReport rep = factorMulderHittmeir(N);
                boolean ok = rep != null
                        && rep.factor().compareTo(ONE) > 0
                        && rep.factor().compareTo(N) < 0
                        && N.mod(rep.factor()).signum() == 0;
                if (!ok) throw new AssertionError("EXP 1B blind MH failed on " + bits + "b N=" + N);
                minP = Math.min(minP, rep.pairsTried()); maxP = Math.max(maxP, rep.pairsTried());
                minI = Math.min(minI, rep.numPrimesI()); maxI = Math.max(maxI, rep.numPrimesI());
                minK = Math.min(minK, rep.numBabySteps()); maxK = Math.max(maxK, rep.numBabySteps());
                if ("FME-gcd".equals(rep.hitChannel())) fmeCnt++;
                else if ("direct-modN".equals(rep.hitChannel())) modNCnt++;
                else throw new AssertionError("Unexpected EXP 1B channel: " + rep.hitChannel());
                sumMs += rep.ms();
            }
            System.out.printf("   %2d  |  %d/%d   |    %3d - %-3d    |    %3d - %-4d    |   %5d - %-6d   |   %d / %d  | %6.1f | [PASS]%n",
                    bits, trials, trials, minP, maxP, minI, maxI, minK, maxK,
                    fmeCnt, modNCnt, (double) sumMs / trials);
            System.out.flush();
        }

        System.out.println("\n=== EXP 2 (Oracle-Aided): PRIME/ANY on [q^{1/3}, 2q^{1/3}] (=1.5x I_q); r=2 sqHit on [q^{1/5}, 2q^{1/5}] (rate N^{-1/10}/ln N; max 300 pairs/N) ===");
        runConjecture21StressTest(64,  60, 300);
        runConjecture21StressTest(80,  60, 300);
        runConjecture21StressTest(96,  60, 300);
        runConjecture21StressTest(112, 40, 300);
    }
}
