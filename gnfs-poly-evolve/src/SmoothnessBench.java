import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;

/**
 * SmoothnessBench (JDK 21+, tested on JDK 27)
 *
 * Recall-verified short-array GNFS line sieve (with explicit prime-power root
 * lifting for p^2 on all p <= B and p^e <= B for small primes) + exact BigInteger
 * B-smoothness certifier comparing Montgomery (2,2), Kleinjung (4,1), and
 * Prest-Zimmermann (3,3) empirical yields against Murphy E predictions.
 */
public final class SmoothnessBench {

    private static final int LOG_SCALE = 16;

    // -------------------------------------------------------------------------
    // 1. Fast Cantor-Zassenhaus Root Finder over F_p (deg <= 4, p <= 50,000)
    // -------------------------------------------------------------------------
    private static int fpDeg(long[] a) {
        int d = a.length - 1;
        while (d > 0 && a[d] == 0) d--;
        return d;
    }

    private static long[] fpTrim(long[] a) {
        return Arrays.copyOf(a, fpDeg(a) + 1);
    }

    private static long modInv(long a, int p) {
        long t = 0, newT = 1, r = p, newR = ((a % p) + p) % p;
        while (newR != 0) {
            long q = r / newR;
            long tmpT = t - q * newT; t = newT; newT = tmpT;
            long tmpR = r - q * newR; r = newR; newR = tmpR;
        }
        return t < 0 ? t + p : t;
    }

    private static long[] fpMakeMonic(long[] aIn, int p) {
        long[] a = fpTrim(aIn);
        int d = a.length - 1;
        if (d == 0 && a[0] == 0) return a;
        long inv = modInv(a[d], p);
        for (int i = 0; i <= d; i++) a[i] = (a[i] * inv) % p;
        return a;
    }

    private static long[] fpMulMod(long[] a, long[] b, long[] mod, int p) {
        int da = fpDeg(a), db = fpDeg(b), dm = fpDeg(mod);
        long[] prod = new long[da + db + 1];
        for (int i = 0; i <= da; i++) {
            if (a[i] == 0) continue;
            for (int j = 0; j <= db; j++) prod[i + j] = (prod[i + j] + a[i] * b[j]) % p;
        }
        for (int i = prod.length - 1; i >= dm; i--) {
            long c = prod[i];
            if (c == 0) continue;
            for (int j = 0; j <= dm; j++) {
                prod[i - dm + j] = (prod[i - dm + j] - c * mod[j]) % p;
                if (prod[i - dm + j] < 0) prod[i - dm + j] += p;
            }
        }
        return fpTrim(Arrays.copyOf(prod, dm));
    }

    private static long[] fpPowMod(long[] base, int exp, long[] mod, int p) {
        long[] res = {1};
        long[] cur = base.clone();
        int e = exp;
        while (e > 0) {
            if ((e & 1) == 1) res = fpMulMod(res, cur, mod, p);
            cur = fpMulMod(cur, cur, mod, p);
            e >>>= 1;
        }
        return res;
    }

    private static long[] fpGcd(long[] aIn, long[] bIn, int p) {
        long[] a = fpTrim(aIn);
        long[] b = fpTrim(bIn);
        while (!(fpDeg(b) == 0 && b[0] == 0)) {
            int da = fpDeg(a), db = fpDeg(b);
            long invB = modInv(b[db], p);
            long[] rem = a.clone();
            for (int i = da; i >= db; i--) {
                long q = (rem[i] * invB) % p;
                if (q == 0) continue;
                for (int j = 0; j <= db; j++) {
                    rem[i - db + j] = (rem[i - db + j] - q * b[j]) % p;
                    if (rem[i - db + j] < 0) rem[i - db + j] += p;
                }
            }
            a = b;
            b = fpTrim(rem);
        }
        return fpMakeMonic(a, p);
    }

    private static long[] fpExactDiv(long[] aIn, long[] bIn, int p) {
        int da = fpDeg(aIn), db = fpDeg(bIn);
        long[] rem = aIn.clone();
        long[] q = new long[da - db + 1];
        long invB = modInv(bIn[db], p);
        for (int i = da; i >= db; i--) {
            long c = (rem[i] * invB) % p;
            q[i - db] = c;
            if (c == 0) continue;
            for (int j = 0; j <= db; j++) {
                rem[i - db + j] = (rem[i - db + j] - c * bIn[j]) % p;
                if (rem[i - db + j] < 0) rem[i - db + j] += p;
            }
        }
        return fpMakeMonic(q, p);
    }

    public static int[] findRootsModP(BigInteger[] poly, int p, Random rng) {
        int d = poly.length - 1;
        BigInteger pBig = BigInteger.valueOf(p);
        long[] f = new long[d + 1];
        for (int i = 0; i <= d; i++) f[i] = poly[i].mod(pBig).longValue();
        f = fpTrim(f);
        int deg = fpDeg(f);
        if (deg == 0) return new int[0];

        if (p <= 64) {
            int[] tmp = new int[deg];
            int cnt = 0;
            for (int r = 0; r < p; r++) {
                long v = f[deg];
                for (int i = deg - 1; i >= 0; i--) v = (v * r + f[i]) % p;
                if (v == 0) tmp[cnt++] = r;
            }
            return Arrays.copyOf(tmp, cnt);
        }

        f = fpMakeMonic(f, p);
        if (deg == 1) return new int[]{(int) ((p - f[0]) % p)};

        long[] xp = fpPowMod(new long[]{0, 1}, p, f, p);
        long[] diff = Arrays.copyOf(xp, Math.max(xp.length, 2));
        diff[1] = (diff[1] - 1 + p) % p;
        long[] g = fpGcd(f, diff, p);
        int dg = fpDeg(g);
        if (dg == 0) return new int[0];

        List<Integer> roots = new ArrayList<>(dg);
        splitDistinctLinearFactors(g, p, rng, roots);
        int[] out = roots.stream().mapToInt(Integer::intValue).toArray();
        Arrays.sort(out);
        return out;
    }

    private static void splitDistinctLinearFactors(
            long[] g, int p, Random rng, List<Integer> roots) {
        int d = fpDeg(g);
        if (d == 0) return;
        if (d == 1) {
            roots.add((int) ((p - g[0]) % p));
            return;
        }
        int halfP = (p - 1) >>> 1;
        while (true) {
            int a = rng.nextInt(p);
            long[] h = fpPowMod(new long[]{a, 1}, halfP, g, p);
            h[0] = (h[0] - 1 + p) % p;
            long[] s = fpGcd(g, h, p);
            int ds = fpDeg(s);
            if (ds > 0 && ds < d) {
                splitDistinctLinearFactors(s, p, rng, roots);
                splitDistinctLinearFactors(fpExactDiv(g, s, p), p, rng, roots);
                return;
            }
        }
    }

    private static long evalPolyModBig(BigInteger[] poly, long x, BigInteger mod) {
        BigInteger bx = BigInteger.valueOf(x);
        BigInteger v = BigInteger.ZERO;
        for (int i = poly.length - 1; i >= 0; i--) {
            v = v.multiply(bx).add(poly[i]).mod(mod);
        }
        return v.longValueExact();
    }

    private static long evalDerivModP(BigInteger[] poly, int r, int p) {
        BigInteger pBig = BigInteger.valueOf(p);
        long v = 0;
        for (int i = poly.length - 1; i >= 1; i--) {
            long c = poly[i].multiply(BigInteger.valueOf(i)).mod(pBig).longValue();
            v = (v * r + c) % p;
        }
        return v;
    }

    private static int valuationInt(BigInteger val, int p) {
        if (val.signum() == 0) return 0;
        BigInteger pBig = BigInteger.valueOf(p);
        BigInteger cur = val.abs();
        int v = 0;
        while (true) {
            BigInteger[] qr = cur.divideAndRemainder(pBig);
            if (qr[1].signum() != 0) return v;
            cur = qr[0];
            v++;
        }
    }

    private static int valuationSmall(int b, int p) {
        int v = 0;
        int cur = b;
        while (cur > 0 && cur % p == 0) { cur /= p; v++; }
        return v;
    }

    // -------------------------------------------------------------------------
    // 2. Factor Base with Prime-Power Lifting & Exact Smoothness Certifier
    // -------------------------------------------------------------------------
    private record PrimePowerEntry(int baseP, long modPe, long[] roots, short logP) {}

    private static final class FactorBase {
        final BigInteger[] poly;
        final GnfsPolyScorer.LogPoly logPoly;
        final int[] primes;
        final int[][] roots;
        final int[] vpLead;
        final short[] logP;
        final PrimePowerEntry[] primePowers;

        FactorBase(BigInteger[] poly, int[] allPrimes, int boundB) {
            this.poly = poly;
            this.logPoly = GnfsPolyScorer.toLogPoly(poly);

            Random rng = new Random(0x517CC1B727220A95L);
            int d = poly.length - 1;
            List<Integer> pL = new ArrayList<>();
            List<int[]> rL = new ArrayList<>();
            List<Integer> vlL = new ArrayList<>();
            List<PrimePowerEntry> ppList = new ArrayList<>();

            for (int p : allPrimes) {
                int[] rts = findRootsModP(poly, p, rng);
                int vLead = valuationInt(poly[d], p);
                if (rts.length > 0 || vLead > 0) {
                    pL.add(p);
                    rL.add(rts);
                    vlL.add(vLead);

                    short lp = (short) Math.round(Math.log(p) * LOG_SCALE);
                    if (rts.length > 0) {
                        liftPrimePowers(poly, p, rts, lp, boundB, ppList);
                    }
                }
            }
            int m = pL.size();
            this.primes = new int[m];
            this.roots = new int[m][];
            this.vpLead = new int[m];
            this.logP = new short[m];
            for (int i = 0; i < m; i++) {
                primes[i] = pL.get(i);
                roots[i] = rL.get(i);
                vpLead[i] = vlL.get(i);
                logP[i] = (short) Math.round(Math.log(primes[i]) * LOG_SCALE);
            }
            this.primePowers = ppList.toArray(PrimePowerEntry[]::new);
        }

        private static void liftPrimePowers(
                BigInteger[] poly, int p, int[] rts, short lp, int boundB, List<PrimePowerEntry> out) {
            long p2 = (long) p * p;
            BigInteger p2Big = BigInteger.valueOf(p2);
            List<Long> p2Roots = new ArrayList<>();
            List<Long> ramifiedStrideP = new ArrayList<>();

            for (int r : rts) {
                long fr = evalPolyModBig(poly, r, p2Big);
                if (fr % p != 0) throw new AssertionError("Root mod p failed mod p^2 check");
                long fp = evalDerivModP(poly, r, p);
                if (fp != 0) {
                    long q = (fr / p) % p;
                    long inv = modInv(fp, p);
                    long t = (p - (q * inv) % p) % p;
                    long r2 = r + t * p;
                    if (evalPolyModBig(poly, r2, p2Big) != 0) {
                        throw new AssertionError("Hensel lift mod p^2 failed");
                    }
                    p2Roots.add(r2);
                } else if (fr == 0) {
                    // f'(r) == 0 (mod p) and f(r) == 0 (mod p^2): every lift r + t*p is a root mod p^2
                    ramifiedStrideP.add((long) r);
                }
            }

            if (!p2Roots.isEmpty()) {
                out.add(new PrimePowerEntry(p, p2, p2Roots.stream().mapToLong(Long::longValue).toArray(), lp));
            }
            if (!ramifiedStrideP.isEmpty()) {
                out.add(new PrimePowerEntry(p, p, ramifiedStrideP.stream().mapToLong(Long::longValue).toArray(), lp));
            }

            // Lift higher prime powers p^e <= boundB (e >= 3, so p <= 36 for B = 50,000)
            if (p2 * p <= boundB) {
                List<Long> curRoots = new ArrayList<>(p2Roots);
                for (long r : ramifiedStrideP) {
                    for (int t = 0; t < p; t++) curRoots.add(r + (long) t * p);
                }
                long curMod = p2;
                while (!curRoots.isEmpty() && curMod <= boundB / p) {
                    long nextMod = curMod * p;
                    BigInteger nextBig = BigInteger.valueOf(nextMod);
                    List<Long> nextRoots = new ArrayList<>();
                    for (long rPrev : curRoots) {
                        for (int t = 0; t < p; t++) {
                            long cand = rPrev + t * curMod;
                            if (evalPolyModBig(poly, cand, nextBig) == 0) {
                                nextRoots.add(cand);
                            }
                        }
                    }
                    if (!nextRoots.isEmpty()) {
                        out.add(new PrimePowerEntry(p, nextMod,
                                nextRoots.stream().mapToLong(Long::longValue).toArray(), lp));
                    }
                    curRoots = nextRoots;
                    curMod = nextMod;
                }
            }
        }

        double approxLogAbs(int a, int b) {
            return GnfsPolyScorer.logAbsHomogeneousEval(logPoly, a, b);
        }

        boolean isExactSmooth(int a, int b) {
            BigInteger val = evalHomogeneous(poly, a, b);
            if (val.signum() == 0) return false;
            val = val.shiftRight(val.getLowestSetBit());
            if (val.equals(BigInteger.ONE)) return true;

            for (int idx = 0; idx < primes.length; idx++) {
                int p = primes[idx];
                if (p == 2) continue;
                int bm = b % p;
                boolean divides;
                if (bm == 0) {
                    divides = vpLead[idx] > 0;
                } else {
                    int am = a % p;
                    if (am < 0) am += p;
                    divides = false;
                    for (int r : roots[idx]) {
                        if ((int) (((long) r * bm) % p) == am) {
                            divides = true;
                            break;
                        }
                    }
                }
                if (!divides) continue;

                BigInteger pBig = BigInteger.valueOf(p);
                BigInteger[] qr = val.divideAndRemainder(pBig);
                while (qr[1].signum() == 0) {
                    val = qr[0];
                    if (val.equals(BigInteger.ONE)) return true;
                    qr = val.divideAndRemainder(pBig);
                }
            }
            return val.equals(BigInteger.ONE);
        }
    }

    private static BigInteger evalHomogeneous(BigInteger[] poly, int a, int b) {
        int d = poly.length - 1;
        BigInteger[] aPow = new BigInteger[d + 1];
        BigInteger[] bPow = new BigInteger[d + 1];
        aPow[0] = BigInteger.ONE;
        bPow[0] = BigInteger.ONE;
        BigInteger ba = BigInteger.valueOf(a);
        BigInteger bb = BigInteger.valueOf(b);
        for (int i = 1; i <= d; i++) {
            aPow[i] = aPow[i - 1].multiply(ba);
            bPow[i] = bPow[i - 1].multiply(bb);
        }
        BigInteger sum = BigInteger.ZERO;
        for (int i = 0; i <= d; i++) {
            if (poly[i].signum() == 0) continue;
            sum = sum.add(poly[i].multiply(aPow[i]).multiply(bPow[d - i]));
        }
        return sum.abs();
    }

    // -------------------------------------------------------------------------
    // 3. Recall-Verified Line Sieve over Skewed Rectangle [-maxA, maxA] x [1, maxB]
    // -------------------------------------------------------------------------
    public record SmoothnessStats(
            int coprimeTested, int smoothF, int smoothG, int bothSmooth,
            int recallAudited, int recallMissed, long ms
    ) {}

    public static SmoothnessStats runLineSieve(
            GnfsPolyScorer.PolyPair pair,
            double skewness,
            double area,
            int boundB,
            int[] allPrimes) {
        long t0 = System.nanoTime();
        FactorBase fbF = new FactorBase(pair.f(), allPrimes, boundB);
        FactorBase fbG = new FactorBase(pair.g(), allPrimes, boundB);

        double halfBox = Math.sqrt(area * 0.8);
        int maxA = Math.max(64, (int) Math.min(250_000, Math.round(halfBox * Math.sqrt(skewness))));
        int maxB = Math.max(8, (int) Math.min(25_000, Math.round(halfBox / Math.sqrt(skewness))));
        int width = 2 * maxA + 1;

        short[] sieveF = new short[width];
        short[] sieveG = new short[width];
        // Recall-safe slack (e^14 ~ 1.2e6 >> B = 50,000) combined with explicit p^2 & small p^e sieving
        short slack = (short) Math.round(14.0 * LOG_SCALE);

        int auditStride = Math.max(1, maxB / 16);
        int coprime = 0, hitF = 0, hitG = 0, hitBoth = 0;
        int recallAudited = 0, recallMissed = 0;

        for (int b = 1; b <= maxB; b++) {
            short baseF = sieveLine(fbF, b, maxA, sieveF);
            short baseG = sieveLine(fbG, b, maxA, sieveG);
            boolean auditLine = (b == 1) || (b % auditStride == 0);

            for (int idx = 0; idx < width; idx++) {
                int a = idx - maxA;
                if (a == 0 || gcdInt(Math.abs(a), b) != 1) continue;
                coprime++;

                int threshF = (int) Math.round(fbF.approxLogAbs(a, b) * LOG_SCALE) - slack;
                int threshG = (int) Math.round(fbG.approxLogAbs(a, b) * LOG_SCALE) - slack;

                boolean candF = (sieveF[idx] + baseF) >= threshF;
                boolean candG = (sieveG[idx] + baseG) >= threshG;

                boolean okF = candF && fbF.isExactSmooth(a, b);
                boolean okG = candG && fbG.isExactSmooth(a, b);

                if (auditLine && (!candF || !candG)) {
                    recallAudited++;
                    if (!candF && fbF.isExactSmooth(a, b)) recallMissed++;
                    if (!candG && fbG.isExactSmooth(a, b)) recallMissed++;
                }

                if (okF) hitF++;
                if (okG) hitG++;
                if (okF && okG) hitBoth++;
            }
        }
        if (recallMissed > 0) {
            throw new AssertionError("Line sieve recall failure: missed " + recallMissed
                    + " exact smooth values out of " + recallAudited + " audited pairs");
        }
        long ms = (System.nanoTime() - t0) / 1_000_000L;
        return new SmoothnessStats(coprime, hitF, hitG, hitBoth, recallAudited, recallMissed, ms);
    }

    private static short sieveLine(FactorBase fb, int b, int maxA, short[] buf) {
        Arrays.fill(buf, (short) 0);
        int width = buf.length;
        short baseOffset = 0;

        // 1. Prime roots p <= B (plus projective roots at infinity when p | b)
        for (int idx = 0; idx < fb.primes.length; idx++) {
            int p = fb.primes[idx];
            short lp = fb.logP[idx];
            int bm = b % p;
            if (bm == 0) {
                if (fb.vpLead[idx] > 0) {
                    int mult = Math.min(fb.vpLead[idx], valuationSmall(b, p));
                    baseOffset += (short) (lp * mult);
                }
                continue;
            }
            for (int r : fb.roots[idx]) {
                int a0 = (int) (((long) r * bm) % p);
                int pos = (int) (((long) a0 + maxA) % p);
                for (int i = pos; i < width; i += p) {
                    buf[i] += lp;
                }
            }
        }

        // 2. Explicit prime-power roots (p^2 for all p <= B; p^e <= B for small primes)
        for (PrimePowerEntry pp : fb.primePowers) {
            if (b % pp.baseP() == 0) continue;
            long q = pp.modPe();
            long bm = b % q;
            short lp = pp.logP();
            for (long r : pp.roots()) {
                long a0 = (r * bm) % q; // r < 2.5e9, bm <= 25,000 => product < 6.25e13 (safe in long)
                long pos = (a0 + maxA) % q;
                for (long i = pos; i < width; i += q) {
                    buf[(int) i] += lp;
                }
            }
        }
        return baseOffset;
    }

    private static int gcdInt(int a, int b) {
        while (b != 0) { int t = a % b; a = b; b = t; }
        return a;
    }

    // -------------------------------------------------------------------------
    // 4. Startup Self-Test & 3-Way 128-Bit Empirical Benchmark
    // -------------------------------------------------------------------------
    private static void verifyCantorZassenhausAndLifting() {
        Random rng = new Random(12345L);
        BigInteger[] testPoly = {
                BigInteger.valueOf(17), BigInteger.valueOf(-23),
                BigInteger.valueOf(11), BigInteger.valueOf(-5), BigInteger.valueOf(3)
        };
        int[] smallPrimes = GnfsPolyScorer.sievePrimes(500);
        for (int p : smallPrimes) {
            int[] cz = findRootsModP(testPoly, p, rng);
            List<Integer> bf = new ArrayList<>();
            BigInteger pBig = BigInteger.valueOf(p);
            for (int r = 0; r < p; r++) {
                if (evalPolyModBig(testPoly, r, pBig) == 0) bf.add(r);
            }
            int[] exp = bf.stream().mapToInt(Integer::intValue).toArray();
            if (!Arrays.equals(cz, exp)) {
                throw new AssertionError("Cantor-Zassenhaus mismatch at p=" + p);
            }
        }
        // Verify prime-power lifting mod p^2 against brute force for all p <= 31
        FactorBase fbTest = new FactorBase(testPoly, GnfsPolyScorer.sievePrimes(31), 50_000);
        for (int p : GnfsPolyScorer.sievePrimes(31)) {
            long p2 = (long) p * p;
            BigInteger p2Big = BigInteger.valueOf(p2);
            List<Long> bf2 = new ArrayList<>();
            for (long r = 0; r < p2; r++) {
                if (evalPolyModBig(testPoly, r, p2Big) == 0) bf2.add(r);
            }
            List<Long> got2 = new ArrayList<>();
            for (PrimePowerEntry pp : fbTest.primePowers) {
                if (pp.baseP() == p && pp.modPe() == p2) {
                    for (long r : pp.roots()) got2.add(r);
                } else if (pp.baseP() == p && pp.modPe() == p) {
                    for (long r : pp.roots()) for (int t = 0; t < p; t++) got2.add(r + (long) t * p);
                }
            }
            got2.sort(Long::compareTo);
            if (!got2.equals(bf2)) {
                throw new AssertionError("Prime-power p^2 lift mismatch at p=" + p);
            }
        }
        System.out.println("Cantor-Zassenhaus (p<=500) & Hensel p^2 lifting (p<=31) verified [PASS]");
    }

    public static void main(String[] args) {
        verifyCantorZassenhausAndLifting();

        int boundB = 50_000;
        int[] allPrimes = GnfsPolyScorer.sievePrimes(boundB);
        double area = 1.2e6;
        GnfsPolyScorer.MurphyParams mp128 = new GnfsPolyScorer.MurphyParams(boundB, boundB, area, 200);
        BigInteger[] moduli = Baselines.generateBalancedSemiprimes(128, 3, 20261215L);
        PolyEvolver.SearchGenome pzGenome = PolyEvolver.SearchGenome.defaultSeed();

        System.out.printf("%n=== 3-WAY RECALL-VERIFIED LINE-SIEVE BENCHMARK (128-bit, n=3, B=%d, A=%.1e) ===%n", boundB, area);
        System.out.println("  Budgets: Mont(2,2) 30 trials | Klei(4,1) 30 trials | PrZi(3,3) defaultSeed (36 trials, top8 alpha)");
        for (int i = 0; i < moduli.length; i++) {
            BigInteger N = moduli[i];
            var r22 = Baselines.montgomeryDeg22(N, 30, mp128);
            var r41 = Baselines.kleinjungNonMonicDeg41(N, 30, mp128);
            var r33 = PolyEvolver.generatePrestZimmermannDeg33(N, pzGenome, mp128);

            var st22 = runLineSieve(r22.pair(), r22.score().optSkewness(), area, boundB, allPrimes);
            var st41 = runLineSieve(r41.pair(), r41.score().optSkewness(), area, boundB, allPrimes);
            var st33 = runLineSieve(r33.pair(), r33.score().optSkewness(), area, boundB, allPrimes);

            System.out.printf("  #%02d Mont(2,2): E=%.3e | norm=%5.2f | alpha=%+6.2f | smoothF=%5d, smoothG=%5d, BOTH=%4d / %d [rec=%d/0] (%d ms)%n",
                    i, r22.score().murphyE(), r22.score().logL2F() + r22.score().logL2G(),
                    r22.score().alphaF() + r22.score().alphaG(),
                    st22.smoothF(), st22.smoothG(), st22.bothSmooth(), st22.coprimeTested(), st22.recallAudited(), st22.ms());
            System.out.printf("  #%02d Klei(4,1): E=%.3e | norm=%5.2f | alpha=%+6.2f | smoothF=%5d, smoothG=%5d, BOTH=%4d / %d [rec=%d/0] (%d ms)%n",
                    i, r41.score().murphyE(), r41.score().logL2F() + r41.score().logL2G(),
                    r41.score().alphaF() + r41.score().alphaG(),
                    st41.smoothF(), st41.smoothG(), st41.bothSmooth(), st41.coprimeTested(), st41.recallAudited(), st41.ms());
            System.out.printf("  #%02d PrZi(3,3): E=%.3e | norm=%5.2f | alpha=%+6.2f | smoothF=%5d, smoothG=%5d, BOTH=%4d / %d [rec=%d/0] (%d ms)%n",
                    i, r33.score().murphyE(), r33.score().logL2F() + r33.score().logL2G(),
                    r33.score().alphaF() + r33.score().alphaG(),
                    st33.smoothF(), st33.smoothG(), st33.bothSmooth(), st33.coprimeTested(), st33.recallAudited(), st33.ms());
        }
    }
}
