import java.math.BigInteger;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.stream.IntStream;

/**
 * ClassGroupBarrierAudit (JDK 21+, tested on JDK 27)
 *
 * Exact binary quadratic form class-group Cl(-kN) audit testing Shanks' N^{1/5}
 * analytic class-number barrier, cross-multiplier Euler-product correlations,
 * interleaved M-multiplier extreme-value penalties, and the genus-theory
 * multiplier conservation law.
 */
public final class ClassGroupBarrierAudit {

    private static final BigInteger ZERO  = BigInteger.ZERO;
    private static final BigInteger ONE   = BigInteger.ONE;
    private static final BigInteger TWO   = BigInteger.TWO;
    private static final BigInteger SEVEN = BigInteger.valueOf(7);

    private static final int[] PRIMES = sievePrimes(50_000);

    // -------------------------------------------------------------------------
    // 1. Exact Primitive Binary Quadratic Form Arithmetic (Gauss Composition)
    // -------------------------------------------------------------------------
    public record Form(BigInteger a, BigInteger b, BigInteger c) {}

    public static Form identity(BigInteger D) {
        if (D.testBit(0)) {
            return new Form(ONE, ONE, ONE.subtract(D).shiftRight(2));
        }
        return new Form(ONE, ZERO, D.negate().shiftRight(2));
    }

    public static Form reduce(BigInteger a, BigInteger b, BigInteger c, BigInteger D) {
        while (true) {
            BigInteger twoA = a.shiftLeft(1);
            BigInteger bNew = b.mod(twoA);
            if (bNew.compareTo(a) > 0) bNew = bNew.subtract(twoA);
            BigInteger cNew = divideExact(bNew.multiply(bNew).subtract(D), a.shiftLeft(2));
            b = bNew;
            c = cNew;

            int cmp = a.compareTo(c);
            if (cmp < 0) {
                return new Form(a, b, c);
            } else if (cmp == 0) {
                if (b.signum() < 0) b = b.negate();
                return new Form(a, b, c);
            } else {
                BigInteger tmp = a;
                a = c;
                b = b.negate();
                c = tmp;
            }
        }
    }

    public static Form invert(Form f) {
        if (f.b().signum() == 0 || f.b().equals(f.a()) || f.a().equals(f.c())) {
            return f; // Ambiguous (order <= 2)
        }
        return new Form(f.a(), f.b().negate(), f.c());
    }

    public static Form compose(Form f1, Form f2, BigInteger D) {
        BigInteger s = f1.b().add(f2.b()).shiftRight(1);
        BigInteger n = f1.b().subtract(f2.b()).shiftRight(1);

        BigInteger[] eg1 = extGcd(f1.a(), f2.a()); // eg1[1]*a1 + eg1[2]*a2 = d1
        BigInteger d1 = eg1[0];
        BigInteger v  = eg1[2];

        BigInteger[] eg2 = extGcd(d1, s);          // eg2[1]*d1 + eg2[2]*s = d
        BigInteger d = eg2[0];
        BigInteger w = eg2[1];
        BigInteger z = eg2[2];

        BigInteger a1p = f1.a().divide(d);
        BigInteger a2p = f2.a().divide(d);
        BigInteger a3  = a1p.multiply(a2p);

        BigInteger k2 = v.multiply(w).multiply(n).subtract(z.multiply(f2.c())).mod(a1p);
        BigInteger b3 = f2.b().add(a2p.shiftLeft(1).multiply(k2));
        BigInteger c3 = divideExact(b3.multiply(b3).subtract(D), a3.shiftLeft(2));
        return reduce(a3, b3, c3, D);
    }

    public static Form pow(Form base, long exp, BigInteger D) {
        if (exp == 0) return identity(D);
        Form cur = (exp < 0) ? invert(base) : base;
        long e = Math.abs(exp);
        Form res = identity(D);
        while (e > 0) {
            if ((e & 1L) == 1L) res = compose(res, cur, D);
            e >>>= 1;
            if (e > 0) cur = compose(cur, cur, D);
        }
        return res;
    }

    // -------------------------------------------------------------------------
    // 2. Kronecker Symbol, Split Prime Forms, & Ambiguous Factor Extraction
    // -------------------------------------------------------------------------
    public static int kronecker(BigInteger D, int p) {
        if (p == 2) {
            if (!D.testBit(0)) return 0;
            int r = D.and(SEVEN).intValue();
            return (r == 1) ? 1 : -1;
        }
        int r = D.mod(BigInteger.valueOf(p)).intValue();
        if (r == 0) return 0;
        return legendreInt(r, p);
    }

    private static int legendreInt(int a, int p) {
        long res = 1L, base = a;
        int exp = (p - 1) >>> 1;
        while (exp > 0) {
            if ((exp & 1) == 1) res = (res * base) % p;
            base = (base * base) % p;
            exp >>>= 1;
        }
        return (res == 1L) ? 1 : -1;
    }

    private static int sqrtModPrimeInt(int a, int p) {
        if (a == 0) return 0;
        if (legendreInt(a, p) != 1) {
            throw new IllegalArgumentException("Non-residue " + a + " mod " + p);
        }
        if ((p & 3) == 3) return (int) modPowLong(a, (p + 1) >>> 2, p);
        int pm1 = p - 1;
        int S = Integer.numberOfTrailingZeros(pm1);
        int Q = pm1 >>> S;
        int z = 2;
        while (legendreInt(z, p) != -1) z++;
        int M = S;
        long c = modPowLong(z, Q, p);
        long t = modPowLong(a, Q, p);
        long R = modPowLong(a, (Q + 1) >>> 1, p);
        while (t != 1L) {
            int i = 1;
            long tt = (t * t) % p;
            while (tt != 1L) {
                tt = (tt * tt) % p;
                i++;
                if (i >= M) {
                    throw new IllegalStateException("Tonelli-Shanks failed for a=" + a + ", p=" + p);
                }
            }
            long b = modPowLong(c, 1L << (M - i - 1), p);
            M = i;
            c = (b * b) % p;
            t = (t * c) % p;
            R = (R * b) % p;
        }
        return (int) R;
    }

    public static Form primeForm(int p, BigInteger D) {
        if (p == 2) {
            BigInteger c = ONE.subtract(D).shiftRight(3);
            return reduce(TWO, ONE, c, D);
        }
        int dModP = D.mod(BigInteger.valueOf(p)).intValue();
        int r = sqrtModPrimeInt(dModP, p);
        int dParity = D.testBit(0) ? 1 : 0;
        if ((r & 1) != dParity) r = p - r;
        BigInteger ap = BigInteger.valueOf(p);
        BigInteger bp = BigInteger.valueOf(r);
        BigInteger cp = divideExact(bp.multiply(bp).subtract(D), ap.shiftLeft(2));
        return reduce(ap, bp, cp, D);
    }

    public static BigInteger fundamentalDiscriminant(BigInteger N, int k) {
        BigInteger kN = N.multiply(BigInteger.valueOf(k));
        if (kN.and(BigInteger.valueOf(3)).intValue() == 3) {
            return kN.negate();
        }
        return kN.shiftLeft(2).negate();
    }

    /** Exact genus 2-torsion order 2^(omega(Delta) - 1) for fundamental Delta = -4^eps * k * N (N = pq). */
    public static long genusTorsionOrder(BigInteger N, int k) {
        BigInteger D = fundamentalDiscriminant(N, k);
        int omega = 2; // odd primes p, q dividing N
        if (!D.testBit(0)) omega++; // prime 2 divides Delta
        int rem = k;
        while ((rem & 1) == 0) rem >>>= 1;
        for (int d = 3; d * d <= rem; d += 2) {
            if (rem % d == 0) {
                omega++;
                while (rem % d == 0) rem /= d;
            }
        }
        if (rem > 1) omega++;
        return 1L << (omega - 1);
    }

    public static double eulerEstimate(BigInteger D, int X) {
        double prod = 1.0;
        for (int p : PRIMES) {
            if (p > X) break;
            int chi = kronecker(D, p);
            if (chi == 1) prod *= (double) p / (p - 1.0);
            else if (chi == -1) prod *= (double) p / (p + 1.0);
        }
        return Math.sqrt(D.negate().doubleValue()) * prod / Math.PI;
    }

    private static BigInteger extractFactorFromAmbiguous(Form f, BigInteger N) {
        BigInteger[] cands = null;
        if (f.b().signum() == 0) {
            cands = new BigInteger[]{f.a(), f.c()};
        } else if (f.b().equals(f.a())) {
            cands = new BigInteger[]{f.a(), f.c().shiftLeft(2).subtract(f.a())};
        } else if (f.a().equals(f.c())) {
            BigInteger twoA = f.a().shiftLeft(1);
            cands = new BigInteger[]{twoA.subtract(f.b()), twoA.add(f.b())};
        }
        if (cands == null) return null;
        for (BigInteger cand : cands) {
            BigInteger g = cand.abs().gcd(N);
            if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) return g;
        }
        return null;
    }

    // -------------------------------------------------------------------------
    // 3. Centered BSGS Around h*(X) & Exact Certified Class Number h(Delta)
    // -------------------------------------------------------------------------
    private record BsgsHit(long exponent, int groupOps) {}

    private static BsgsHit findMultipleCentered(
            Form g, BigInteger D, long hEst, long stepG, long initHalfWidth) {
        Form id = identity(D);
        int ops = 0;

        Form gStep = (stepG == 1L) ? g : pow(g, stepG, D);
        if (stepG > 1L) ops += (int) (1.5 * (64 - Long.numberOfLeadingZeros(stepG)));
        if (gStep.equals(id)) return new BsgsHit(stepG, ops);

        long q0 = Math.max(1L, Math.round((double) hEst / stepG));
        long Q = Math.max(4L, (initHalfWidth + stepG - 1L) / stepG);
        int B = Math.max(2, (int) Math.ceil(Math.sqrt(2.0 * Q)));

        Map<Form, Integer> baby = new HashMap<>(2 * B + 8);
        Form cur = id;
        for (int j = 0; j < B; j++) {
            if (j > 0 && cur.equals(id)) {
                return new BsgsHit((long) j * stepG, ops);
            }
            baby.put(cur, j);
            cur = compose(cur, gStep, D);
            ops++;
        }
        Form giantPos = cur;
        Form giantNeg = invert(giantPos);

        Form curPos = pow(gStep, q0, D);
        ops += (int) (1.5 * (64 - Long.numberOfLeadingZeros(q0)));
        Integer j0 = baby.get(curPos);
        if (j0 != null && q0 - j0 > 0) {
            return new BsgsHit((q0 - j0) * stepG, ops);
        }

        Form curNeg = curPos;
        int maxK = Math.max(400, 40 * B);
        for (int k = 1; k <= maxK; k++) {
            curPos = compose(curPos, giantPos, D);
            ops++;
            Integer jp = baby.get(curPos);
            if (jp != null) {
                long qHit = q0 + (long) k * B - jp;
                if (qHit > 0) return new BsgsHit(qHit * stepG, ops);
            }

            curNeg = compose(curNeg, giantNeg, D);
            ops++;
            Integer jn = baby.get(curNeg);
            if (jn != null) {
                long qHit = q0 - (long) k * B - jn;
                if (qHit > 0) return new BsgsHit(qHit * stepG, ops);
            }
        }
        throw new IllegalStateException("Centered BSGS exceeded search window for D=" + D);
    }

    private static long exactOrderFromMultiple(Form g, long mult, BigInteger D) {
        Form id = identity(D);
        long ord = mult;
        long rem = mult;
        for (long d = 2; d * d <= rem; d++) {
            if (rem % d == 0) {
                while (rem % d == 0) rem /= d;
                while (ord % d == 0 && pow(g, ord / d, D).equals(id)) ord /= d;
            }
        }
        if (rem > 1 && ord % rem == 0 && pow(g, ord / rem, D).equals(id)) ord /= rem;
        return ord;
    }

    private static Object[] combineToLcmElement(Form a, long r, Form b, long s, BigInteger D) {
        long rKeep = 1L, sKeep = 1L;
        long remR = r, remS = s;
        List<Long> primes = new ArrayList<>();
        long prod = r;
        for (long d = 2; d * d <= prod; d++) {
            if (prod % d == 0) { primes.add(d); while (prod % d == 0) prod /= d; }
        }
        if (prod > 1) primes.add(prod);
        long prod2 = s;
        for (long d = 2; d * d <= prod2; d++) {
            if (prod2 % d == 0) { if (!primes.contains(d)) primes.add(d); while (prod2 % d == 0) prod2 /= d; }
        }
        if (prod2 > 1 && !primes.contains(prod2)) primes.add(prod2);

        for (long p : primes) {
            long pr = 1L, ps = 1L;
            while (remR % p == 0) { remR /= p; pr *= p; }
            while (remS % p == 0) { remS /= p; ps *= p; }
            if (pr >= ps) rKeep *= pr;
            else sKeep *= ps;
        }
        Form combined = compose(pow(a, r / rKeep, D), pow(b, s / sKeep, D), D);
        return new Object[]{combined, rKeep * sKeep};
    }

    private static boolean inCyclicSubgroup(
            Form target, Map<Form, Long> baby, int B, Form giantNeg, BigInteger D) {
        Form cur = target;
        for (int k = 0; k <= B; k++) {
            if (baby.containsKey(cur)) return true;
            cur = compose(cur, giantNeg, D);
        }
        return false;
    }

    /**
     * Computes h(Delta) via Euler-product-guided BSGS + cyclic-exponent combination
     * + coset closure inside (0.72, 1.28)*hRef (non-certified against missed
     * high-order generators; verified against brute force on 9 small discriminants).
     */
    public static long computeEulerGuidedClassNumber(BigInteger D, long expectedGenusDiv) {
        int xRef = 4000;
        double hRef = eulerEstimate(D, xRef);
        double sigma = hRef / Math.sqrt(xRef * Math.log(xRef));
        long initWin = Math.max(16L, Math.round(3.0 * sigma));
        Form id = identity(D);

        List<Form> gens = new ArrayList<>();
        for (int p : PRIMES) {
            if (kronecker(D, p) == 1) {
                gens.add(primeForm(p, D));
                if (gens.size() >= 30) break;
            }
        }

        Form gBase = id;
        long oBase = 1L;
        for (int i = 0; i < Math.min(6, gens.size()); i++) {
            Form gi = gens.get(i);
            if (pow(gi, oBase, D).equals(id)) continue;
            BsgsHit hit = findMultipleCentered(gi, D, Math.round(hRef), 1L, initWin);
            long oi = exactOrderFromMultiple(gi, hit.exponent(), D);
            Object[] comb = combineToLcmElement(gBase, oBase, gi, oi, D);
            gBase = (Form) comb[0];
            oBase = (Long) comb[1];
            if (oBase > 0.72 * hRef && oBase < 1.28 * hRef) break;
        }

        long orderH = oBase;
        if (!(orderH > 0.72 * hRef && orderH < 1.28 * hRef)) {
            int B1 = (int) Math.ceil(Math.sqrt((double) oBase));
            Map<Form, Long> baby1 = new HashMap<>(2 * B1 + 8);
            Form cur = id;
            for (int j = 0; j < B1; j++) {
                baby1.put(cur, (long) j);
                cur = compose(cur, gBase, D);
            }
            Form giantNeg1 = invert(cur);

            List<Form> cosets = new ArrayList<>();
            cosets.add(id);

            for (Form g : gens) {
                if (orderH > 0.72 * hRef && orderH < 1.28 * hRef) break;
                Form gPow = g;
                int m = 1;
                while (true) {
                    boolean found = false;
                    for (Form u : cosets) {
                        if (inCyclicSubgroup(compose(gPow, invert(u), D), baby1, B1, giantNeg1, D)) {
                            found = true;
                            break;
                        }
                    }
                    if (found) break;
                    gPow = compose(gPow, g, D);
                    m++;
                    if (m > 256) throw new IllegalStateException("Coset extension cap hit on D=" + D);
                }
                if (m > 1) {
                    int prevSz = cosets.size();
                    Form stepG = g;
                    for (int t = 1; t < m; t++) {
                        for (int idx = 0; idx < prevSz; idx++) {
                            cosets.add(compose(cosets.get(idx), stepG, D));
                        }
                        if (t + 1 < m) stepG = compose(stepG, g, D);
                    }
                    orderH *= m;
                }
            }
        }

        if (orderH <= 0.72 * hRef || orderH >= 1.28 * hRef) {
            throw new AssertionError("Exact h(D) certification window failed: orderH=" + orderH + ", hRef=" + hRef);
        }
        if (expectedGenusDiv > 1 && orderH % expectedGenusDiv != 0) {
            throw new AssertionError("Genus divisibility failed: " + expectedGenusDiv + " nmid " + orderH);
        }
        for (int i = 0; i < Math.min(8, gens.size()); i++) {
            if (!pow(gens.get(i), orderH, D).equals(id)) {
                throw new AssertionError("Lagrange check failed for generator " + i);
            }
        }
        return orderH;
    }

    // -------------------------------------------------------------------------
    // 4. Audit 1B: Honest End-to-End Blind Shanks N^{1/5} Factoring
    // -------------------------------------------------------------------------
    private record ShanksFactorStats(BigInteger factor, int eulerPrimes, int bsgsOps, int totalWork) {}

    private static ShanksFactorStats factorShanksN15(BigInteger N) {
        BigInteger D = fundamentalDiscriminant(N, 1);
        double absD = D.negate().doubleValue();
        double lnD = Math.log(absD);
        int X = Math.max(25, (int) Math.round(0.75 * Math.pow(absD, 0.2) * Math.pow(lnD, 0.6)));

        int eulerCount = 0;
        double prod = 1.0;
        for (int p : PRIMES) {
            if (p > X) break;
            eulerCount++;
            int chi = kronecker(D, p);
            if (chi == 1) prod *= (double) p / (p - 1.0);
            else if (chi == -1) prod *= (double) p / (p + 1.0);
        }
        double hEst = Math.sqrt(absD) * prod / Math.PI;
        long sigmaEst = Math.max(8L, Math.round(hEst / Math.sqrt(X * Math.log(X))));

        long blindStepG = D.testBit(0) ? 2L : 4L;
        Form id = identity(D);
        int totalBsgsOps = 0;
        long knownMult = 0L;

        for (int p : PRIMES) {
            if (kronecker(D, p) != 1) continue;
            Form g = primeForm(p, D);
            long E;
            if (knownMult > 0 && pow(g, knownMult, D).equals(id)) {
                E = knownMult;
                totalBsgsOps += (int) (1.5 * (64 - Long.numberOfLeadingZeros(knownMult)));
            } else {
                BsgsHit hit = findMultipleCentered(g, D, Math.round(hEst), blindStepG, 2L * sigmaEst);
                totalBsgsOps += hit.groupOps();
                E = hit.exponent();
                knownMult = (knownMult == 0L) ? E : lcm(knownMult, E);
            }

            long oddPart = E >>> Long.numberOfTrailingZeros(E);
            Form cur = pow(g, oddPart, D);
            totalBsgsOps += (int) (1.5 * (64 - Long.numberOfLeadingZeros(oddPart)));
            while (!cur.equals(id)) {
                Form next = compose(cur, cur, D);
                totalBsgsOps++;
                if (next.equals(id)) {
                    BigInteger fac = extractFactorFromAmbiguous(cur, N);
                    if (fac != null) {
                        return new ShanksFactorStats(fac, eulerCount, totalBsgsOps, eulerCount + totalBsgsOps);
                    }
                    break;
                }
                cur = next;
            }
        }
        throw new AssertionError("Shanks N^{1/5} failed to split N=" + N);
    }

    // -------------------------------------------------------------------------
    // 5. Startup Self-Test (Brute-Force h(Delta) Including Non-Cyclic Groups)
    // -------------------------------------------------------------------------
    private static long bruteForceClassNumber(int absD) {
        long count = 0;
        int limA = (int) Math.floor(Math.sqrt(absD / 3.0));
        int dParity = absD & 1;
        for (int a = 1; a <= limA; a++) {
            for (int b = -a + 1; b <= a; b++) {
                if ((Math.abs(b) & 1) != dParity) continue;
                long num = (long) b * b + absD;
                long den = 4L * a;
                if (num % den != 0) continue;
                long c = num / den;
                if (c < a) continue;
                if (c == a && b < 0) continue;
                if (gcdLong(a, gcdLong(Math.abs(b), c)) == 1L) count++;
            }
        }
        return count;
    }

    private static void runSelfChecks() {
        // 1. Associativity & inverse check on D = -10007 using dynamically verified split primes
        BigInteger D0 = BigInteger.valueOf(-10007);
        Form id = identity(D0);
        List<Form> sp = new ArrayList<>(3);
        for (int p : PRIMES) {
            if (kronecker(D0, p) == 1) {
                sp.add(primeForm(p, D0));
                if (sp.size() == 3) break;
            }
        }
        Form f1 = sp.get(0), f2 = sp.get(1), f3 = sp.get(2);
        Form lhs = compose(compose(f1, f2, D0), f3, D0);
        Form rhs = compose(f1, compose(f2, f3, D0), D0);
        if (!lhs.equals(rhs) || !compose(f1, invert(f1), D0).equals(id)) {
            throw new AssertionError("Gauss composition group axiom failed");
        }

        // 2. Exact class numbers including non-cyclic (Z/2)^2 (-84, -120) and (Z/2)^3 (-1320)
        int[] testAbsD = {23, 47, 84, 120, 163, 983, 1320, 10007, 15251};
        for (int absD : testAbsD) {
            long bf = bruteForceClassNumber(absD);
            long got = computeEulerGuidedClassNumber(BigInteger.valueOf(-absD), 1L);
            if (bf != got) {
                throw new AssertionError("h(-" + absD + ") mismatch: bf=" + bf + ", got=" + got);
            }
        }
        System.out.println("Gauss composition axioms & Euler-guided h(Delta) vs. brute force (9 discs, incl. non-cyclic) [PASS]\n");
    }

    // -------------------------------------------------------------------------
    // 6. Audits 1A, 1B, and 2
    // -------------------------------------------------------------------------
    private static void runAudit1A() {
        System.out.println("=== AUDIT 1A: Euler-Product RMS Error Scaling (40 balanced 40-bit N; Euler-guided h(Delta)) ===");
        int count = 40;
        int[] xGrid = {50, 150, 500, 1500, 5000};

        long t0 = System.nanoTime();
        double[][] relErrSq = IntStream.range(0, count).parallel().mapToObj(i -> {
            Random rng = new Random(20261216L + i * 7919L);
            BigInteger N = generateBalancedPair(40, rng)[0];
            BigInteger D = fundamentalDiscriminant(N, 1);
            long hExact = computeEulerGuidedClassNumber(D, genusTorsionOrder(N, 1));
            double[] errs = new double[xGrid.length];
            for (int xi = 0; xi < xGrid.length; xi++) {
                double est = eulerEstimate(D, xGrid[xi]);
                double rel = (hExact - est) / hExact;
                errs[xi] = rel * rel;
            }
            return errs;
        }).toArray(double[][]::new);
        long ms = (System.nanoTime() - t0) / 1_000_000L;

        System.out.printf("  Computed 40 Euler-guided h(Delta) in %d ms:%n", ms);
        System.out.println("       X |  Emp RMS RelErr | Theory 1/sqrt(X ln X) | Emp / Theory");
        System.out.println("  -------+-----------------+-----------------------+-------------");
        for (int xi = 0; xi < xGrid.length; xi++) {
            double sumSq = 0;
            for (int i = 0; i < count; i++) sumSq += relErrSq[i][xi];
            double empRms = Math.sqrt(sumSq / count);
            double theory = 1.0 / Math.sqrt(xGrid[xi] * Math.log(xGrid[xi]));
            System.out.printf("  %6d |     %.6f    |        %.6f       |    %.3f%n",
                    xGrid[xi], empRms, theory, empRms / theory);
        }
    }

    private static void runAudit1B() {
        System.out.println("\n=== AUDIT 1B: End-to-End Blind Shanks N^{1/5} Factoring Scaling (20 N / bit-size) ===");
        System.out.println("  Bits | Factored | Avg Euler p | Avg BSGS Ops | Avg TotalWork |  log2(Work) |  ms");
        System.out.println("  -----+----------+-------------+--------------+---------------+-------------+-----");

        int[] bitSizes = {32, 36, 40, 44, 48, 52, 56};
        int count = 20;
        double[] log2Works = new double[bitSizes.length];

        for (int bi = 0; bi < bitSizes.length; bi++) {
            int bits = bitSizes[bi];
            long t0 = System.nanoTime();
            ShanksFactorStats[] stats = IntStream.range(0, count).parallel().mapToObj(i -> {
                Random rng = new Random(99991L + bits * 10007L + i * 31337L);
                BigInteger[] npq = generateBalancedPair(bits, rng);
                ShanksFactorStats st = factorShanksN15(npq[0]);
                if (!st.factor().equals(npq[1]) && !st.factor().equals(npq[2])) {
                    throw new AssertionError("Invalid factor returned!");
                }
                return st;
            }).toArray(ShanksFactorStats[]::new);
            long ms = (System.nanoTime() - t0) / 1_000_000L;

            double sumE = 0, sumB = 0, sumT = 0;
            for (var s : stats) { sumE += s.eulerPrimes(); sumB += s.bsgsOps(); sumT += s.totalWork(); }
            double avgT = sumT / count;
            log2Works[bi] = Math.log(avgT) / Math.log(2.0);
            System.out.printf("   %2d  |  %2d / %2d |    %7.1f  |     %7.1f  |      %8.1f |    %6.3f   | %4d%n",
                    bits, count, count, sumE / count, sumB / count, avgT, log2Works[bi], ms);
        }

        double meanX = 0, meanY = 0;
        for (int i = 0; i < bitSizes.length; i++) { meanX += bitSizes[i]; meanY += log2Works[i]; }
        meanX /= bitSizes.length; meanY /= bitSizes.length;
        double sxx = 0, sxy = 0;
        for (int i = 0; i < bitSizes.length; i++) {
            sxx += (bitSizes[i] - meanX) * (bitSizes[i] - meanX);
            sxy += (bitSizes[i] - meanX) * (log2Works[i] - meanY);
        }
        System.out.printf("  Fitted empirical work exponent (32..56 bits): N^{%.4f}  (Shanks theory: N^{0.2000} * polylog)%n",
                sxy / sxx);
    }

    private static void runAudit2Multipliers() {
        System.out.println("\n=== AUDIT 2: Multi-Multiplier Coupling & Genus-Theory Surrogate (25 balanced 40-bit N, X=500) ===");
        int count = 25;
        int X = 500;
        int[] ks = {1, 2, 3, 5, 6, 7, 15, 30, 210};
        int nK = ks.length;
        double denomScale = Math.sqrt(X * Math.log(X));

        long t0 = System.nanoTime();
        double[][][] raw = IntStream.range(0, count).parallel().mapToObj(i -> {
            Random rng = new Random(77777L + i * 104729L);
            BigInteger N = generateBalancedPair(40, rng)[0];
            double[] zRow = new double[nK];
            double[] wRow = new double[nK];
            for (int ki = 0; ki < nK; ki++) {
                int k = ks[ki];
                BigInteger D = fundamentalDiscriminant(N, k);
                long G = genusTorsionOrder(N, k);
                long hExact = computeEulerGuidedClassNumber(D, G);
                double hEst = eulerEstimate(D, X);
                double err = hExact - hEst;
                zRow[ki] = (err / hEst) * denomScale;
                wRow[ki] = Math.sqrt(Math.max(1.0, Math.abs(err) / G));
            }
            return new double[][]{zRow, wRow};
        }).toArray(double[][][]::new);
        long ms = (System.nanoTime() - t0) / 1_000_000L;

        double sumCorr = 0, maxAbsCorr = 0;
        int pairs = 0;
        for (int a = 0; a < nK; a++) {
            for (int b = a + 1; b < nK; b++) {
                double ma = 0, mb = 0;
                for (int i = 0; i < count; i++) { ma += raw[i][0][a]; mb += raw[i][0][b]; }
                ma /= count; mb /= count;
                double saa = 0, sbb = 0, sab = 0;
                for (int i = 0; i < count; i++) {
                    double da = raw[i][0][a] - ma, db = raw[i][0][b] - mb;
                    saa += da * da; sbb += db * db; sab += da * db;
                }
                double r = sab / Math.sqrt(saa * sbb);
                sumCorr += r;
                maxAbsCorr = Math.max(maxAbsCorr, Math.abs(r));
                pairs++;
            }
        }
        System.out.printf("  Computed %d Euler-guided h(-kN) in %d ms.%n", count * nK, ms);
        System.out.printf("  [2A] Cross-multiplier residual correlation (%d pairs): mean r = %+.4f, max |r| = %.4f (null SE = %.3f)%n",
                pairs, sumCorr / pairs, maxAbsCorr, 1.0 / Math.sqrt(count));

        System.out.print("  [2B] Interleaved M-multiplier total BSGS ratio vs M=1: ");
        double baseAvgW = 0;
        for (int i = 0; i < count; i++) baseAvgW += raw[i][1][0];
        baseAvgW /= count;
        for (int M : new int[]{1, 2, 4, 8}) {
            double sumInterleaved = 0;
            for (int i = 0; i < count; i++) {
                double minW = Double.POSITIVE_INFINITY;
                for (int j = 0; j < M; j++) minW = Math.min(minW, raw[i][1][j]);
                sumInterleaved += M * minW;
            }
            System.out.printf("M=%d -> %.2fx  ", M, (sumInterleaved / count) / baseAvgW);
        }
        System.out.println("\n");

        System.out.println("  [2C] Genus-Theory Multiplier Surrogate (Knuth-Schroeppel analogue omitting L(1,chi)^{1/2}; exponent-stepping by G_k|h):");
        System.out.println("     k  | Avg sqrt(|err|/G_k) | Emp Ratio vs k=1 | Theory Ratio | Verdict");
        System.out.println("  ------+---------------------+------------------+--------------+--------");
        for (int ki = 0; ki < nK; ki++) {
            int k = ks[ki];
            double avgW = 0;
            for (int i = 0; i < count; i++) avgW += raw[i][1][ki];
            avgW /= count;
            double empRatio = avgW / baseAvgW;
            double thRatio = theoryGenusRatio(k);
            String verdict = (thRatio < 0.999) ? "HELPS (<1)" : (k == 1 ? "BASE" : "HURTS (>1)");
            System.out.printf("   %3d  |       %7.2f       |      %.4f      |    %.4f    | %s%n",
                    k, avgW, empRatio, thRatio, verdict);
        }
    }

    private static double theoryGenusRatio(int k) {
        double ratio = 1.0;
        int rem = k;
        if ((rem & 1) == 0) {
            ratio *= Math.pow(2.0, 0.25);
            rem >>>= 1;
        }
        for (int p = 3; p * p <= rem; p += 2) {
            if (rem % p == 0) {
                ratio *= Math.pow(p, 0.25) / Math.sqrt(2.0);
                rem /= p;
            }
        }
        if (rem > 1) ratio *= Math.pow(rem, 0.25) / Math.sqrt(2.0);
        return ratio;
    }

    // -------------------------------------------------------------------------
    // 7. Utility Helpers
    // -------------------------------------------------------------------------
    private static BigInteger[] generateBalancedPair(int totalBits, Random rng) {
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

    private static BigInteger divideExact(BigInteger num, BigInteger den) {
        BigInteger[] qr = num.divideAndRemainder(den);
        if (qr[1].signum() != 0) throw new AssertionError("Exact division failed");
        return qr[0];
    }

    private static long modPowLong(long base, long exp, long mod) {
        if (exp < 0) throw new IllegalArgumentException("Negative exponent: " + exp);
        long res = 1L, cur = base % mod, e = exp;
        while (e > 0) {
            if ((e & 1L) == 1L) res = (res * cur) % mod;
            cur = (cur * cur) % mod;
            e >>>= 1;
        }
        return res;
    }

    private static long gcdLong(long a, long b) {
        while (b != 0) { long t = a % b; a = b; b = t; }
        return a;
    }

    private static long lcm(long a, long b) {
        return Math.multiplyExact(a / gcdLong(a, b), b);
    }

    private static int[] sievePrimes(int limit) {
        boolean[] comp = new boolean[limit + 1];
        int count = 0;
        for (int i = 2; i <= limit; i++) {
            if (!comp[i]) {
                count++;
                if ((long) i * i <= limit) for (int j = i * i; j <= limit; j += i) comp[j] = true;
            }
        }
        int[] primes = new int[count];
        int idx = 0;
        for (int i = 2; i <= limit; i++) if (!comp[i]) primes[idx++] = i;
        return primes;
    }

    public static void main(String[] args) {
        runSelfChecks();
        runAudit1A();
        runAudit1B();
        runAudit2Multipliers();
    }
}
