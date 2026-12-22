import java.math.BigInteger;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Random;
import java.util.Set;

/**
 * StructuredFmeProbe (JDK 21+, tested on JDK 27)
 *
 *   Probe 1 (Wall 3): Exact 2D Gauss reduction on the unrounded (1,1) Laurent
 *     Taylor lattice (scaled by p0^3 / Delta) generating Harvey-Hittmeir
 *     exponents E_l = a_l*N + b_l - u_l across L consecutive intervals around p
 *     on 64-, 96-, and 128-bit balanced semiprimes; tests BSGS shifts, mod-M
 *     occupancy, and first/second differences against IID uniform behavior.
 *   Probe 2: Exact root-count and lcm-bit inflation audit for odd squarefree
 *     composite moduli vs. prime-only moduli in [L, 2L] (for coupled net-work
 *     ratios without hard-coded pair estimates, see MulderHittmeirAuditV2 Audit 2B).
 */
public final class StructuredFmeProbe {

    private static final BigInteger ZERO = BigInteger.ZERO;
    private static final BigInteger ONE  = BigInteger.ONE;
    private static final BigInteger TWO  = BigInteger.TWO;

    // -------------------------------------------------------------------------
    // 1. Exact Unrounded 2D Gauss Reduction for Harvey-Hittmeir (1,1) Lattice
    // -------------------------------------------------------------------------
    private record LaurentStep(BigInteger a, BigInteger b, BigInteger u, BigInteger E, BigInteger maxErr) {}

    private static BigInteger dot2(BigInteger[] x, BigInteger[] y) {
        return x[0].multiply(y[0]).add(x[1].multiply(y[1]));
    }

    /**
     * Exact 2D Gauss reduction on the rational (1,1) Laurent Taylor lattice around p0
     * for g(x) = a*(N/x) + b*x on |x - p0| <= deltaInt.
     * Multiplying the rational basis by p0^3 / deltaInt yields an exact integer lattice
     * with zero fixed-point rounding error.
     */
    private static LaurentStep solveHarveyHittmeirStep(BigInteger N, BigInteger p0, BigInteger deltaInt) {
        BigInteger p0Sq = p0.multiply(p0);
        BigInteger p0Cube = p0Sq.multiply(p0);

        // Exact integer scaling by p0^3 / Delta:
        //   phi_{-1}(x) = N/x -> (-N*Delta/p0^2, +N*Delta^2/p0^3) ==> (-N*p0, +N*Delta)
        //   phi_{+1}(x) = x   -> (+Delta, 0)                      ==> (+p0^3, 0)
        BigInteger[] v0Init = {N.negate().multiply(p0), N.multiply(deltaInt)};
        BigInteger[] v1Init = {p0Cube, ZERO};

        BigInteger initDet2 = v0Init[0].multiply(v1Init[1]).subtract(v0Init[1].multiply(v1Init[0]));
        BigInteger initGramDet = initDet2.multiply(initDet2);

        BigInteger[] v0 = v0Init.clone();
        BigInteger[] v1 = v1Init.clone();
        BigInteger[] c0 = {ONE, ZERO};
        BigInteger[] c1 = {ZERO, ONE};

        BigInteger n0 = dot2(v0, v0);
        BigInteger n1 = dot2(v1, v1);
        while (true) {
            if (n1.compareTo(n0) < 0) {
                BigInteger[] tv = v0; v0 = v1; v1 = tv;
                BigInteger[] tc = c0; c0 = c1; c1 = tc;
                BigInteger tn = n0; n0 = n1; n1 = tn;
            }
            if (n0.signum() == 0) break;
            BigInteger dot01 = dot2(v0, v1);
            if (dot01.abs().shiftLeft(1).compareTo(n0) <= 0) break;
            BigInteger mu = roundedDiv(dot01, n0);
            if (mu.signum() == 0) break;
            v1[0] = v1[0].subtract(mu.multiply(v0[0]));
            v1[1] = v1[1].subtract(mu.multiply(v0[1]));
            c1[0] = c1[0].subtract(mu.multiply(c0[0]));
            c1[1] = c1[1].subtract(mu.multiply(c0[1]));
            n1 = dot2(v1, v1);
        }

        // Exact post-reduction certification: unimodularity, U*B_in == B_out,
        // recomputed Gram determinant, and exact 2D Gauss SVP optimality.
        BigInteger detU = c0[0].multiply(c1[1]).subtract(c0[1].multiply(c1[0]));
        if (!detU.abs().equals(ONE)) {
            throw new AssertionError("2D Gauss |det(U)| != 1");
        }
        for (int col = 0; col < 2; col++) {
            BigInteger chk0 = c0[0].multiply(v0Init[col]).add(c0[1].multiply(v1Init[col]));
            BigInteger chk1 = c1[0].multiply(v0Init[col]).add(c1[1].multiply(v1Init[col]));
            if (!chk0.equals(v0[col]) || !chk1.equals(v1[col])) {
                throw new AssertionError("2D Gauss U*B_in != B_out");
            }
        }
        BigInteger cross = dot2(v0, v1);
        BigInteger finalGramDet = n0.multiply(n1).subtract(cross.multiply(cross));
        if (!finalGramDet.equals(initGramDet)) {
            throw new AssertionError("2D Gauss recomputed Gram det mismatch");
        }
        if (n0.compareTo(n1) > 0 || cross.abs().shiftLeft(1).compareTo(n0) > 0) {
            throw new AssertionError("2D Gauss SVP optimality condition failed");
        }

        BigInteger a = c0[0];
        BigInteger b = c0[1];
        if (a.signum() < 0 || (a.signum() == 0 && b.signum() < 0)) {
            a = a.negate();
            b = b.negate();
        }

        // Exact nearest integer u = round(a*N/p0 + b*p0)
        BigInteger u = roundedDiv(a.multiply(N).add(b.multiply(p0Sq)), p0);
        BigInteger E = a.multiply(N).add(b).subtract(u);

        // Exact max error over [p0 - Delta, p0 + Delta], including interior extremum sqrt(aN/b)
        BigInteger xLo = p0.subtract(deltaInt);
        BigInteger xHi = p0.add(deltaInt);
        BigInteger maxErr = exactCeilAbsErr(N, xLo, a, b, u).max(exactCeilAbsErr(N, xHi, a, b, u));
        if (a.signum() > 0 && b.signum() > 0) {
            BigInteger xMin = a.multiply(N).divide(b).sqrt();
            if (xMin.compareTo(xLo) >= 0 && xMin.compareTo(xHi) <= 0) {
                maxErr = maxErr.max(exactCeilAbsErr(N, xMin, a, b, u));
            }
            BigInteger xMinPlus = xMin.add(ONE);
            if (xMinPlus.compareTo(xLo) >= 0 && xMinPlus.compareTo(xHi) <= 0) {
                maxErr = maxErr.max(exactCeilAbsErr(N, xMinPlus, a, b, u));
            }
        }
        return new LaurentStep(a, b, u, E, maxErr);
    }

    private static BigInteger exactCeilAbsErr(
            BigInteger N, BigInteger x, BigInteger a, BigInteger b, BigInteger u) {
        BigInteger num = a.multiply(N).add(b.multiply(x.multiply(x))).subtract(u.multiply(x)).abs();
        BigInteger[] qr = num.divideAndRemainder(x);
        return (qr[1].signum() == 0) ? qr[0] : qr[0].add(ONE);
    }

    // -------------------------------------------------------------------------
    // 2. Probe 1: Wall 3 — Harvey-Hittmeir Exponent & BSGS Shift Audit
    // -------------------------------------------------------------------------
    private static void runWall3Probe(int totalBits, int L, long seed) {
        Random rng = new Random(seed ^ (totalBits * 31337L));
        BigInteger[] npq = generateBalancedPair(totalBits, rng);
        BigInteger N = npq[0], p = npq[1], q = npq[2];

        // Optimal N^{1/5} half-width: Delta = floor(p * N^{-1/5}) ~ p^0.60
        BigInteger deltaInt = bigPowFraction(p, 0.60);
        if (deltaInt.compareTo(BigInteger.valueOf(16)) < 0) deltaInt = BigInteger.valueOf(16);
        BigInteger step = deltaInt.shiftLeft(1);

        // Place true factor p inside the middle interval l = L/2 (offset +Delta/3 from center)
        int targetIdx = L / 2;
        BigInteger p0Target = p.subtract(deltaInt.divide(BigInteger.valueOf(3)));
        BigInteger p0Start = p0Target.subtract(step.multiply(BigInteger.valueOf(targetIdx)));

        LaurentStep[] steps = new LaurentStep[L];
        BigInteger[] errs = new BigInteger[L];
        for (int l = 0; l < L; l++) {
            BigInteger p0 = p0Start.add(step.multiply(BigInteger.valueOf(l)));
            steps[l] = solveHarveyHittmeirStep(N, p0, deltaInt);
            errs[l] = steps[l].maxErr();
        }

        // Direct non-tautological BSGS collision check: 2^E == 2^kTrue (mod p) and |kTrue| <= maxErr
        LaurentStep hit = steps[targetIdx];
        BigInteger gp = hit.a().multiply(q).add(hit.b().multiply(p));
        BigInteger kTrue = gp.subtract(hit.u());
        BigInteger twoInv = TWO.modInverse(p);
        BigInteger lhsModP = (hit.E().signum() >= 0)
                ? TWO.modPow(hit.E(), p)
                : twoInv.modPow(hit.E().negate(), p);
        BigInteger rhsModP = (kTrue.signum() >= 0)
                ? TWO.modPow(kTrue, p)
                : twoInv.modPow(kTrue.negate(), p);
        if (!lhsModP.equals(rhsModP) || kTrue.abs().compareTo(hit.maxErr()) > 0) {
            throw new AssertionError("Harvey-Hittmeir BSGS collision/bound self-check failed: "
                    + "lhsModP=" + lhsModP + ", rhsModP=" + rhsModP
                    + ", |kTrue|=" + kTrue.abs() + ", maxErr=" + hit.maxErr());
        }

        Arrays.sort(errs);
        BigInteger medK = errs[L / 2];
        BigInteger MExact = medK.sqrt().add(ONE);
        int MProbe = (MExact.compareTo(BigInteger.valueOf(200)) >= 0) ? 200 : MExact.intValueExact();

        // 1. Run-length statistics of identical (a_l, b_l) vectors
        int runs = 1;
        int maxRun = 1, curRun = 1;
        for (int l = 1; l < L; l++) {
            if (steps[l].a().equals(steps[l - 1].a()) && steps[l].b().equals(steps[l - 1].b())) {
                curRun++;
                if (curRun > maxRun) maxRun = curRun;
            } else {
                runs++;
                curRun = 1;
            }
        }
        double avgRunLen = (double) L / runs;

        // 2. Unique BSGS shifted exponents {E_l - i * MExact} for l < L, i < MProbe
        Set<BigInteger> shiftedSet = new HashSet<>(L * MProbe * 2);
        for (int l = 0; l < L; l++) {
            BigInteger e = steps[l].E();
            for (int i = 0; i < MProbe; i++) {
                shiftedSet.add(e.subtract(MExact.multiply(BigInteger.valueOf(i))));
            }
        }
        double uniqueShiftRatio = (double) shiftedSet.size() / ((double) L * MProbe);

        // 3. Residue occupancy of E_l mod MExact vs. IID uniform expectation
        Set<BigInteger> modMSet = new HashSet<>(L * 2);
        for (int l = 0; l < L; l++) modMSet.add(steps[l].E().mod(MExact));
        double mDbl = MExact.doubleValue();
        double expectedModM = mDbl * (1.0 - Math.pow(1.0 - 1.0 / mDbl, L));

        // 4. Unique first differences Delta E_l and second differences Delta^2 E_l
        Set<BigInteger> d1Set = new HashSet<>(L * 2);
        Set<BigInteger> d2Set = new HashSet<>(L * 2);
        for (int l = 1; l < L; l++) {
            d1Set.add(steps[l].E().subtract(steps[l - 1].E()));
        }
        for (int l = 2; l < L; l++) {
            BigInteger d2 = steps[l].E().subtract(steps[l - 1].E().shiftLeft(1)).add(steps[l - 2].E());
            d2Set.add(d2);
        }

        System.out.printf("  %3d-bit | medK=%8s (M=%5s) | (a,b) avgRun=%4.2f (max=%2d) | uniqShifts=%.5f | modM=%4d (IID %5.1f) | d1=%.3f d2=%.3f | [CERT]%n",
                totalBits, medK.toString(), MExact.toString(),
                avgRunLen, maxRun, uniqueShiftRatio,
                modMSet.size(), expectedModM,
                (double) d1Set.size() / (L - 1),
                (double) d2Set.size() / (L - 2));
    }

    // -------------------------------------------------------------------------
    // 3. Probe 2: Exact Prime vs. Squarefree-Composite Root & lcm-Bit Audit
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

    private static int legendreSymbol(long aIn, int p) {
        long a = ((aIn % p) + p) % p;
        if (a == 0) return 0;
        long res = 1;
        long base = a;
        int exp = (p - 1) >>> 1;
        while (exp > 0) {
            if ((exp & 1) == 1) res = (res * base) % p;
            base = (base * base) % p;
            exp >>>= 1;
        }
        return (res == 1) ? 1 : -1;
    }

    private static void runCompositeTradeoffAudit() {
        System.out.println("\n=== PROBE 2: Exact Prime vs. Odd-Squarefree [L, 2L] Root & lcm-Bit Audit (single 96-bit N) ===");
        System.out.println("  (Exact root and lcm counts only; see MulderHittmeirAuditV2 Audit 2B for coupled per-modulus NetWork)");
        System.out.println("     L   | Prime QR | PrimeRoots | SF QR Moduli | SF TotalRoots | RootRatio | SF/L   | lcmBits(P / SF)  | lcmRatio");
        System.out.println("  -------+----------+------------+--------------+---------------+-----------+--------+------------------+---------");

        Random rng = new Random(20261216L);
        BigInteger N = generateBalancedPair(96, rng)[0];
        BigInteger fourN = N.shiftLeft(2); // (a, b) = (1, 1)

        int[] Ls = {100, 300, 1000, 3000, 10000};
        for (int L : Ls) {
            int U = 2 * L;
            int[] spf = buildSpfSieve(U);

            byte[] leg = new byte[U + 1];
            for (int p = 3; p <= U; p++) {
                if (spf[p] == p) {
                    leg[p] = (byte) legendreSymbol(fourN.mod(BigInteger.valueOf(p)).longValue(), p);
                }
            }

            int primeQrCount = 0;
            double primeLcmBits = 0.0;
            int sfQrCount = 0;
            long sfTotalRoots = 0;
            boolean[] usedPrimeInSf = new boolean[U + 1];

            for (int d = L; d <= U; d++) {
                if ((d & 1) == 0) continue; // odd moduli only
                if (spf[d] == d) {
                    if (leg[d] == 1) {
                        primeQrCount++;
                        primeLcmBits += 2.0 * Math.log(d) / Math.log(2.0);
                    }
                }
                int x = d;
                int omega = 0;
                boolean ok = true;
                while (x > 1) {
                    int p = spf[x];
                    x /= p;
                    if (x % p == 0 || leg[p] != 1) { ok = false; break; }
                    omega++;
                }
                if (ok && omega >= 1) {
                    sfQrCount++;
                    sfTotalRoots += (1L << omega);
                    int y = d;
                    while (y > 1) {
                        int p = spf[y];
                        usedPrimeInSf[p] = true;
                        y /= p;
                    }
                }
            }

            double sfLcmBits = 0.0;
            for (int p = 3; p <= U; p++) {
                if (usedPrimeInSf[p]) sfLcmBits += 2.0 * Math.log(p) / Math.log(2.0);
            }

            long primeRoots = 2L * primeQrCount;
            double rootRatio = (double) sfTotalRoots / Math.max(1, primeRoots);
            double lcmRatio = sfLcmBits / Math.max(1.0, primeLcmBits);

            System.out.printf("  %6d |   %5d  |    %6d  |     %6d   |      %7d  |   %5.2fx  | %.4f | %7.0f / %7.0f |  %5.2fx%n",
                    L, primeQrCount, primeRoots, sfQrCount, sfTotalRoots,
                    rootRatio, (double) sfTotalRoots / L, primeLcmBits, sfLcmBits, lcmRatio);
        }
    }

    // -------------------------------------------------------------------------
    // 4. Utilities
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

    private static BigInteger roundedDiv(BigInteger num, BigInteger den) {
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        BigInteger half = den.shiftRight(1);
        return (num.signum() >= 0) ? num.add(half).divide(den) : num.subtract(half).divide(den);
    }

    private static double logBig(BigInteger x) {
        BigInteger a = x.abs();
        if (a.signum() == 0) return Double.NEGATIVE_INFINITY;
        int sh = Math.max(0, a.bitLength() - 53);
        return Math.log(a.shiftRight(sh).doubleValue()) + sh * Math.log(2.0);
    }

    private static BigInteger bigPowFraction(BigInteger base, double exp) {
        double log2Val = (logBig(base) / Math.log(2.0)) * exp;
        int shift = Math.max(0, (int) Math.floor(log2Val) - 50);
        double mant = Math.pow(2.0, log2Val - shift);
        return BigInteger.valueOf(Math.max(1L, Math.round(mant))).shiftLeft(shift);
    }

    public static void main(String[] args) {
        System.out.println("=== PROBE 1 (WALL 3, Oracle-Aided): Unrounded Exact-Gauss Harvey-Hittmeir FME Audit (L = 1000) ===");
        runWall3Probe(64,  1000, 20261216L);
        runWall3Probe(96,  1000, 20261216L);
        runWall3Probe(128, 1000, 20261216L);

        runCompositeTradeoffAudit();
    }
}
