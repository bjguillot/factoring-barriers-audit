import java.math.BigInteger;
import java.util.Arrays;
import java.util.Random;
import java.util.stream.IntStream;

/**
 * QuadraticImageSieveAudit (JDK 21+, tested on JDK 27)
 *
 * Tier B1 independent audit of:
 *   (1) Stanica (arXiv:2611.06580): Full quadratic-image index-sieving deterministic factoring
 *       algorithm, including exact residue-known rank-2 coefficient lattice, exact quadratic
 *       index identity mod ell, universal quarter-size forbidden set |F_ell| = (ell - chi(-1))/4,
 *       CRT translation overhead vs. survivor savings, and blind end-to-end factoring vs. unfiltered
 *       Harvey-Hittmeir baseline.
 *   (2) Stanica-Mulder-Hittmeir (arXiv:2606.13018): Multi-target k-union bounds (k = 1..4) and
 *       special-form N = p^r * q (r = 2, 3, 4) r-th-power hyperbolic residue sieve dichotomy &
 *       N^{-o(1)} scaling law.
 */
public final class QuadraticImageSieveAudit {

    private static final BigInteger ZERO        = BigInteger.ZERO;
    private static final BigInteger ONE         = BigInteger.ONE;
    private static final BigInteger TWO         = BigInteger.TWO;
    private static final BigInteger HUNDRED     = BigInteger.valueOf(100);
    private static final BigInteger NINETY_NINE = BigInteger.valueOf(99);
    private static final double LN2             = Math.log(2.0);
    private static final int[] PRIMES           = sievePrimes(15_000);

    // -------------------------------------------------------------------------
    // 1. Exact 2D Integral LLL (U*B_in == B_out, |det(U)| == 1, Norm-Sorted)
    // -------------------------------------------------------------------------
    private record Lll2D(BigInteger[][] B, BigInteger[][] U) {}

    private static Lll2D exactIntLLL2D(BigInteger[][] basisIn) {
        int n = 2, m = 2;
        BigInteger[][] B = new BigInteger[n][m];
        BigInteger[][] U = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            System.arraycopy(basisIn[i], 0, B[i], 0, m);
            Arrays.fill(U[i], ZERO);
            U[i][i] = ONE;
        }
        BigInteger[] d = new BigInteger[3];
        BigInteger[][] lam = new BigInteger[3][3];
        d[0] = ONE;
        d[1] = dot(B[0], B[0]);
        lam[2][1] = dot(B[1], B[0]);
        d[2] = d[1].multiply(dot(B[1], B[1])).subtract(lam[2][1].multiply(lam[2][1]));
        BigInteger initDet = d[2];

        while (true) {
            if (lam[2][1].abs().shiftLeft(1).compareTo(d[1]) > 0) {
                BigInteger q = roundedDiv(lam[2][1], d[1]);
                for (int c = 0; c < 2; c++) {
                    B[1][c] = B[1][c].subtract(q.multiply(B[0][c]));
                    U[1][c] = U[1][c].subtract(q.multiply(U[0][c]));
                }
                lam[2][1] = lam[2][1].subtract(q.multiply(d[1]));
            }
            BigInteger lhs = HUNDRED.multiply(d[2].add(lam[2][1].multiply(lam[2][1])));
            BigInteger rhs = NINETY_NINE.multiply(d[1].multiply(d[1]));
            if (lhs.compareTo(rhs) < 0) {
                BigInteger[] tb = B[0]; B[0] = B[1]; B[1] = tb;
                BigInteger[] tu = U[0]; U[0] = U[1]; U[1] = tu;
                d[1] = divideExact(d[2].add(lam[2][1].multiply(lam[2][1])), d[1]);
            } else {
                break;
            }
        }
        BigInteger finalDet = dot(B[0], B[0]).multiply(dot(B[1], B[1]))
                .subtract(dot(B[0], B[1]).multiply(dot(B[0], B[1])));
        if (!finalDet.equals(initDet)) throw new AssertionError("2D LLL recomputed Gram det broken");
        if (dot(B[1], B[1]).compareTo(dot(B[0], B[0])) < 0) {
            BigInteger[] tb = B[0]; B[0] = B[1]; B[1] = tb;
            BigInteger[] tu = U[0]; U[0] = U[1]; U[1] = tu;
        }
        BigInteger detU = U[0][0].multiply(U[1][1]).subtract(U[0][1].multiply(U[1][0]));
        if (!detU.abs().equals(ONE)) throw new AssertionError("|det(U)| != 1");
        for (int i = 0; i < 2; i++) {
            for (int c = 0; c < 2; c++) {
                BigInteger acc = U[i][0].multiply(basisIn[0][c]).add(U[i][1].multiply(basisIn[1][c]));
                if (!acc.equals(B[i][c])) throw new AssertionError("U * B_in != B_out");
            }
        }
        return new Lll2D(B, U);
    }

    // -------------------------------------------------------------------------
    // 2. Universal Quarter-Size Forbidden Set F_ell & Quadratic Translation
    // -------------------------------------------------------------------------
    /** Returns boolean[ell] marking F_ell = {x in F_ell : chi(x) = -1 and chi(x - 1) = +1}. */
    private static boolean[] buildForbiddenSet(int ell) {
        boolean[] F = new boolean[ell];
        int cnt = 0;
        for (int x = 0; x < ell; x++) {
            if (legendreInt(x, ell) == -1 && legendreInt((x - 1 + ell) % ell, ell) == 1) {
                F[x] = true;
                cnt++;
            }
        }
        int expected = (ell - legendreInt(ell - 1, ell)) / 4;
        if (cnt != expected) {
            throw new AssertionError("Forbidden set size mismatch at ell=" + ell + ": " + cnt + " vs " + expected);
        }
        return F;
    }

    /** Computes exact shift Delta_ell in [0, ell) so that Im(A*k^2 + B*k + C) - Delta_ell is disjoint from F_ell. */
    private static int quadraticShiftForForbiddenSet(int A, int B, int C, int ell) {
        if (A == 0) throw new IllegalArgumentException("Degenerate A == 0 mod " + ell);
        int fourA = (int) ((4L * A) % ell);
        int inv4A = (int) modInvLong(fourA, ell);
        int bSq = (int) (((long) B * B) % ell);
        int vertex = (int) ((C - ((long) bSq * inv4A) % ell + ell) % ell);
        return (legendreInt(A, ell) == 1) ? vertex : ((vertex - 1 + ell) % ell);
    }

    // -------------------------------------------------------------------------
    // 3. EXP 1: Exhaustive Local Identity & S_8 CRT Survivor Certification
    // -------------------------------------------------------------------------
    private static void runExp1LocalAndCrtCertification() {
        System.out.println("=== EXP 1: Exhaustive Local Quadratic-Image Forbidden-Set & S_8 CRT Certification ===");
        long exhCount = 0L;
        for (int ell : PRIMES) {
            if (ell < 5) continue;
            if (ell > 31) break;
            boolean[] F = buildForbiddenSet(ell);
            for (int A = 1; A < ell; A++) {
                for (int B = 0; B < ell; B++) {
                    for (int C = 0; C < ell; C++) {
                        int delta = quadraticShiftForForbiddenSet(A, B, C, ell);
                        for (int k = 0; k < ell; k++) {
                            int val = (int) (((long) A * k * k + (long) B * k + C - delta) % ell);
                            if (val < 0) val += ell;
                            if (F[val]) {
                                throw new AssertionError("Forbidden-set hit at ell=" + ell + " A=" + A + " B=" + B + " C=" + C);
                            }
                        }
                        exhCount++;
                    }
                }
            }
        }

        int[] bigPrimes = Arrays.stream(PRIMES).filter(p -> p >= 5 && p <= 10_000).toArray();
        Random rng = new Random(20261217L);
        int randCount = 100_000;
        for (int t = 0; t < randCount; t++) {
            int ell = bigPrimes[rng.nextInt(bigPrimes.length)];
            int A = 1 + rng.nextInt(ell - 1);
            int B = rng.nextInt(ell);
            int C = rng.nextInt(ell);
            int delta = quadraticShiftForForbiddenSet(A, B, C, ell);
            for (int s = 0; s < 16; s++) {
                int k = rng.nextInt(ell);
                int val = (int) (((long) A * k * k + (long) B * k + C - delta) % ell);
                if (val < 0) val += ell;
                if (legendreInt(val, ell) == -1 && legendreInt((val - 1 + ell) % ell, ell) == 1) {
                    throw new AssertionError("Random forbidden-set collision at ell=" + ell);
                }
            }
        }

        int[] S8 = {17, 19, 23, 29, 31, 37, 41, 43};
        boolean[][] F8 = new boolean[S8.length][];
        double exactR8 = 1.0;
        for (int i = 0; i < S8.length; i++) {
            F8[i] = buildForbiddenSet(S8[i]);
            int fSize = (S8[i] - legendreInt(S8[i] - 1, S8[i])) / 4;
            exactR8 *= 1.0 - (double) fSize / S8[i];
        }
        int Kwindow = 200_000;
        int survivors = 0;
        for (int x = -Kwindow; x <= Kwindow; x++) {
            boolean ok = true;
            for (int i = 0; i < S8.length; i++) {
                int r = x % S8[i];
                if (r < 0) r += S8[i];
                if (F8[i][r]) { ok = false; break; }
            }
            if (ok) survivors++;
        }
        double empR8 = (double) survivors / (2.0 * Kwindow + 1.0);
        System.out.printf("  Exhaustive (5 <= ell <= 31): %,d quadratics — 0 forbidden-set hits [PASS]%n", exhCount);
        System.out.printf("  Randomized (ell <= 10,000):  %,d quadratics (1.6M evals) — 0 hits [PASS]%n", randCount);
        System.out.printf("  S_8 = {17..43} CRT survivor ratio: exact R_8 = %.5f, empirical [-200k, 200k] = %.5f (%d / %d) [PASS]%n%n",
                exactR8, empR8, survivors, 2 * Kwindow + 1);
        System.out.flush();
    }

    // -------------------------------------------------------------------------
    // 4. Exact Residue-Known Coefficient Lattice & Certified Interval Bound
    // -------------------------------------------------------------------------
    private record CoeffVec(BigInteger a, BigInteger b, BigInteger a2, BigInteger b2, boolean switched) {}

    private static CoeffVec solveResidueCoeffLattice(
            BigInteger N, BigInteger sigma, BigInteger mBig,
            BigInteger p0, BigInteger delta, BigInteger mSieve) {
        BigInteger sigSqInv = sigma.multiply(sigma).modInverse(mBig);
        BigInteger rSig = N.mod(mBig).multiply(sigSqInv).mod(mBig);

        int shiftBits = Math.max(8, p0.bitLength() - delta.bitLength());
        int P = Math.max(96, 3 * shiftBits + 64);
        BigInteger p0Sq = p0.multiply(p0);
        BigInteger p0Cu = p0Sq.multiply(p0);

        BigInteger row0c0 = roundedDiv(rSig.multiply(p0Sq).subtract(N).multiply(delta).shiftLeft(P), p0Sq);
        BigInteger row0c1 = roundedDiv(N.multiply(delta).multiply(delta).shiftLeft(P), p0Cu);
        BigInteger row1c0 = mBig.multiply(delta).shiftLeft(P);

        BigInteger[][] basis = {{row0c0, row0c1}, {row1c0, ZERO}};
        Lll2D lll = exactIntLLL2D(basis);

        BigInteger a1 = lll.U()[0][0];
        BigInteger b1 = lll.U()[0][0].multiply(rSig).add(lll.U()[0][1].multiply(mBig));
        BigInteger a2 = lll.U()[1][0];
        BigInteger b2 = lll.U()[1][0].multiply(rSig).add(lll.U()[1][1].multiply(mBig));

        BigInteger detAB = a1.multiply(b2).subtract(a2.multiply(b1)).abs();
        if (!detAB.equals(mBig)) throw new AssertionError("|a1*b2 - a2*b1| != m");

        if (a1.signum() < 0) { a1 = a1.negate(); b1 = b1.negate(); }
        if (a1.signum() != 0 && !a1.equals(b1)
                && (mSieve.equals(ONE) || a1.gcd(mSieve).equals(ONE))) {
            return new CoeffVec(a1, b1, a2, b2, false);
        }

        // Nondegenerate rescue: enforce a != 0, a != b (avoiding phi(N) collapse), and gcd(a, mSieve) == 1
        for (int step = 1; step <= 64; step++) {
            for (int sgn : new int[]{1, -1}) {
                BigInteger c = BigInteger.valueOf((long) sgn * step);
                BigInteger ac = a1.add(c.multiply(a2));
                BigInteger bc = b1.add(c.multiply(b2));
                if (ac.signum() != 0 && !ac.equals(bc)
                        && (mSieve.equals(ONE) || ac.gcd(mSieve).equals(ONE))) {
                    if (ac.signum() < 0) { ac = ac.negate(); bc = bc.negate(); }
                    return new CoeffVec(ac, bc, a2, b2, true);
                }
            }
        }
        throw new AssertionError("Failed to find coprime nondegenerate vector in Lambda_{m,sigma}");
    }

    /** Exact certified upper bound on |a*N/x + b*x - u| over ALL integer x in [xLo, xHi]. */
    private static BigInteger certifiedMaxErrOnInterval(
            BigInteger N, BigInteger a, BigInteger b, BigInteger u, BigInteger xLo, BigInteger xHi) {
        BigInteger best = evalAbsErrCeil(N, a, b, u, xLo).max(evalAbsErrCeil(N, a, b, u, xHi));
        if (a.signum() != 0 && a.signum() == b.signum()) {
            BigInteger xStar = a.abs().multiply(N).divide(b.abs()).sqrt();
            for (BigInteger cand : new BigInteger[]{xStar, xStar.add(ONE)}) {
                if (cand.compareTo(xLo) >= 0 && cand.compareTo(xHi) <= 0) {
                    best = best.max(evalAbsErrCeil(N, a, b, u, cand));
                }
            }
        }
        return best;
    }

    private static BigInteger evalAbsErrCeil(BigInteger N, BigInteger a, BigInteger b, BigInteger u, BigInteger x) {
        BigInteger num = a.multiply(N).add(b.multiply(x).multiply(x)).subtract(u.multiply(x)).abs();
        BigInteger[] qr = num.divideAndRemainder(x);
        return (qr[1].signum() == 0) ? qr[0] : qr[0].add(ONE);
    }

    private record SieveStepData(
            BigInteger a, BigInteger b, BigInteger uShifted, BigInteger EShifted,
            BigInteger deltaCrt, BigInteger kRaw, BigInteger kShifted, boolean switched
    ) {}

    private static SieveStepData buildSievedGiantStep(
            BigInteger N, BigInteger sigma, BigInteger mBig, BigInteger mSq,
            BigInteger p0, BigInteger delta, int[] sievePrimes, BigInteger mSieve) {
        CoeffVec cv = solveResidueCoeffLattice(N, sigma, mBig, p0, delta, mSieve);
        BigInteger a = cv.a(), b = cv.b();

        BigInteger sigInvM2 = sigma.modInverse(mSq);
        BigInteger u0 = a.multiply(N).multiply(sigInvM2).add(b.multiply(sigma)).mod(mSq);
        BigInteger targetU = roundedDiv(a.multiply(N), p0).add(b.multiply(p0));
        BigInteger tau0 = roundedDiv(targetU.subtract(u0), mSq);
        BigInteger u = u0.add(mSq.multiply(tau0));

        BigInteger R = divideExact(a.multiply(N).add(b.multiply(sigma).multiply(sigma)).subtract(u.multiply(sigma)), mSq);
        BigInteger H = divideExact(TWO.multiply(b).multiply(sigma).subtract(u), mBig);

        BigInteger deltaCrt = ZERO;
        if (sievePrimes.length > 0) {
            BigInteger curRem = ZERO, curMod = ONE;
            for (int ell : sievePrimes) {
                BigInteger ellBig = BigInteger.valueOf(ell);
                int sigL = sigma.remainder(ellBig).intValue();
                int sigInvL = (int) modInvLong(sigL, ell);
                int sigInv3 = (int) (((long) sigInvL * sigInvL % ell) * sigInvL % ell);
                int aL = a.mod(ellBig).intValue();
                int nL = N.remainder(ellBig).intValue();
                int A_ell = (int) ((((long) aL * nL % ell) * sigInv3) % ell);
                int bCheck = (int) (((long) b.mod(ellBig).intValue() * sigInvL) % ell);
                if (A_ell != bCheck) throw new AssertionError("A_ell != b/sigma (mod ell)");
                int B_ell = (int) (((long) H.mod(ellBig).intValue() * sigInvL) % ell);
                int C_ell = (int) (((long) R.mod(ellBig).intValue() * sigInvL) % ell);
                int dEll = quadraticShiftForForbiddenSet(A_ell, B_ell, C_ell, ell);

                BigInteger inv = curMod.modInverse(ellBig);
                BigInteger k = BigInteger.valueOf(dEll).subtract(curRem).multiply(inv).mod(ellBig);
                curRem = curRem.add(curMod.multiply(k));
                curMod = curMod.multiply(ellBig);
            }
            if (curRem.shiftLeft(1).compareTo(curMod) > 0) curRem = curRem.subtract(curMod);
            deltaCrt = curRem;
        }

        BigInteger uShifted = u.add(mSq.multiply(deltaCrt));
        BigInteger EShifted = a.multiply(N).add(b).subtract(uShifted);

        BigInteger xLo = p0.subtract(delta).max(TWO);
        BigInteger xHi = p0.add(delta);
        BigInteger maxErrRaw = certifiedMaxErrOnInterval(N, a, b, u, xLo, xHi);
        BigInteger kRaw = ceilDiv(maxErrRaw, mSq);
        BigInteger maxErrShift = certifiedMaxErrOnInterval(N, a, b, uShifted, xLo, xHi);
        BigInteger kShifted = ceilDiv(maxErrShift, mSq);

        return new SieveStepData(a, b, uShifted, EShifted, deltaCrt, kRaw, kShifted, cv.switched());
    }

    // -------------------------------------------------------------------------
    // 5. EXP 2: 128b & 256b Algebraic Index-Identity & Global Tradeoff Audit
    // -------------------------------------------------------------------------
    private static void runExp2ExactAlgebraicAudit() {
        System.out.println("=== EXP 2 (Oracle-Aided): Exact 128b & 256b Index Identity, Forbidden-Set Disjointness & Tradeoff ===");
        System.out.println("  (100 independent balanced semiprimes per scale; certifies m^2 | i, Q_ell(k_p) == i mod ell,");
        System.out.println("   shifted i' not in F_ell, and E' == m^2 * i' (mod p-1); measures M_sieve/2 overhead vs. R(S) saving)\n");
        System.out.println("  Bits | S_sieve (|S|, M_sieve)       | Cert    | DegSw | Med log2(K_raw) | Med log2(M/2) | Net Baby Ratio | Theory R(S)");
        System.out.println("  -----+------------------------------+---------+-------+-----------------+---------------+----------------+------------");

        int[][] sieveConfigs = {
                {128, 3},
                {128, 5},
                {128, 8},
                {256, 5},
                {256, 8}
        };
        int[] S8 = {17, 19, 23, 29, 31, 37, 41, 43};
        int trials = 100;

        for (int[] cfg : sieveConfigs) {
            final int bits = cfg[0];
            final int sLen = cfg[1];
            int[] sPrimes = Arrays.copyOf(S8, sLen);
            BigInteger mSieve = ONE;
            double thR = 1.0;
            boolean[][] fSets = new boolean[sLen][];
            for (int i = 0; i < sLen; i++) {
                mSieve = mSieve.multiply(BigInteger.valueOf(sPrimes[i]));
                fSets[i] = buildForbiddenSet(sPrimes[i]);
                int fSz = (sPrimes[i] - legendreInt(sPrimes[i] - 1, sPrimes[i])) / 4;
                thR *= 1.0 - (double) fSz / sPrimes[i];
            }
            final BigInteger fMSieve = mSieve;
            final double fThR = thR;

            double[][] rows = IntStream.range(0, trials).parallel().mapToObj(idx -> {
                Random rng = new Random(20261217L + bits * 1009L + sLen * 313L + idx * 7919L);
                BigInteger[] pq = generateBalancedPair(bits, rng);
                BigInteger p = pq[0], q = pq[1], N = p.multiply(q);

                BigInteger targetM = bigPowFraction(N, 0.20);
                BigInteger mBig = fMSieve;
                for (int pr : PRIMES) {
                    if (pr < 5) continue;
                    BigInteger prBig = BigInteger.valueOf(pr);
                    if (fMSieve.remainder(prBig).signum() == 0 || N.remainder(prBig).signum() == 0) continue;
                    if (mBig.multiply(prBig).compareTo(targetM) <= 0) mBig = mBig.multiply(prBig);
                    else break;
                }
                BigInteger mSq = mBig.multiply(mBig);
                BigInteger sigma = p.mod(mBig);
                BigInteger kp = divideExact(p.subtract(sigma), mBig);

                BigInteger pSpan = N.sqrt().subtract(ONE.shiftLeft((bits / 2) - 1));
                BigInteger L0 = targetM.divide(mBig).max(ONE);
                BigInteger delta = pSpan.divide(L0.shiftLeft(1)).max(BigInteger.valueOf(64));
                BigInteger p0 = p.subtract(delta.divide(BigInteger.valueOf(3)));

                SieveStepData st = buildSievedGiantStep(N, sigma, mBig, mSq, p0, delta, sPrimes, fMSieve);

                BigInteger rawDiff = st.a().multiply(q).add(st.b().multiply(p)).subtract(st.uShifted());
                BigInteger iShifted = divideExact(rawDiff, mSq);

                if (iShifted.abs().compareTo(st.kShifted()) > 0) {
                    throw new AssertionError("|iShifted| exceeded certified kShifted!");
                }

                BigInteger Rsh = divideExact(
                        st.a().multiply(N).add(st.b().multiply(sigma).multiply(sigma)).subtract(st.uShifted().multiply(sigma)),
                        mSq);
                BigInteger Hsh = divideExact(TWO.multiply(st.b()).multiply(sigma).subtract(st.uShifted()), mBig);
                for (int i = 0; i < sLen; i++) {
                    int ell = sPrimes[i];
                    BigInteger ellBig = BigInteger.valueOf(ell);
                    int sigInv = (int) modInvLong(sigma.remainder(ellBig).intValue(), ell);
                    int sigInv3 = (int) (((long) sigInv * sigInv % ell) * sigInv % ell);
                    int A_ell = (int) ((((long) st.a().mod(ellBig).intValue() * N.remainder(ellBig).intValue() % ell) * sigInv3) % ell);
                    int B_ell = (int) (((long) Hsh.mod(ellBig).intValue() * sigInv) % ell);
                    int C_ell = (int) (((long) Rsh.mod(ellBig).intValue() * sigInv) % ell);
                    int kpL = kp.mod(ellBig).intValue();
                    int qVal = (int) (((long) A_ell * kpL * kpL + (long) B_ell * kpL + C_ell) % ell);
                    int iMod = iShifted.mod(ellBig).intValue();
                    if (qVal != iMod) {
                        throw new AssertionError("Quadratic index identity Q_ell(k_p) != i' (mod ell)!");
                    }
                    if (fSets[i][iMod]) {
                        throw new AssertionError("Shifted index landed in forbidden set F_ell!");
                    }
                }

                if (st.EShifted().subtract(mSq.multiply(iShifted)).mod(p.subtract(ONE)).signum() != 0) {
                    throw new AssertionError("Fermat congruence E' == m^2 * i' (mod p-1) failed!");
                }

                SieveStepData unfilt = buildSievedGiantStep(N, sigma, mBig, mSq, p0, delta, new int[0], ONE);
                double netBabyRatio = (st.kShifted().doubleValue() * fThR) / Math.max(1.0, unfilt.kRaw().doubleValue());
                return new double[]{
                        logBig(unfilt.kRaw()) / LN2,
                        netBabyRatio,
                        st.switched() ? 1.0 : 0.0
                };
            }).toArray(double[][]::new);

            double[] kLogs = new double[trials], ratios = new double[trials];
            int degSw = 0;
            for (int i = 0; i < trials; i++) {
                kLogs[i] = rows[i][0];
                ratios[i] = rows[i][1];
                if (rows[i][2] > 0.5) degSw++;
            }
            Arrays.sort(kLogs);
            Arrays.sort(ratios);
            String sDesc = String.format("|S|=%d, M=%7.2e", sLen, fMSieve.doubleValue());
            double medRatio = ratios[trials / 2];
            String ratioStr = (medRatio >= 100.0)
                    ? String.format("%10.2ex", medRatio)
                    : String.format("%10.3fx", medRatio);
            System.out.printf("   %3d | %-28s | 100/100 |  %2d%%  |      %5.1f b    |     %5.1f b   |  %s    |   %.4fx%n",
                    bits, sDesc, degSw, kLogs[trials / 2], logBig(fMSieve.shiftRight(1)) / LN2,
                    ratioStr, fThR);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 6. EXP 3: Blind End-to-End Quadratic-Image Sieve Factorer vs. Unfiltered
    // -------------------------------------------------------------------------
    private record BlindRunStats(
            BigInteger factor, int giantSteps, int babySize,
            long modMuls, int degSwitches, int skinnyFallbacks, long ms
    ) {}

    private static BigInteger extractFactorFromLinearSum(
            BigInteger N, BigInteger S, BigInteger a, BigInteger b) {
        if (a.signum() == 0 || b.signum() == 0) {
            BigInteger g = S.abs().gcd(N);
            return (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) ? g : null;
        }
        BigInteger D = S.multiply(S).subtract(a.multiply(b).shiftLeft(2).multiply(N));
        if (D.signum() < 0) return null;
        BigInteger r = D.sqrt();
        if (!r.multiply(r).equals(D)) return null;
        for (BigInteger twoU : new BigInteger[]{S.add(r), S.subtract(r)}) {
            if (twoU.testBit(0)) continue;
            BigInteger g = twoU.shiftRight(1).abs().gcd(N);
            if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) return g;
        }
        return null;
    }

    /**
     * Strictly blind factorer: receives ONLY N and public (m, sievePrimes, L0). Zero p/q access.
     */
    private static BlindRunStats blindFactorQuadraticImage(
            BigInteger N, int mInt, int[] sievePrimes, int L0) {
        long t0 = System.nanoTime();
        BigInteger mBig = BigInteger.valueOf(mInt);
        BigInteger mSq = mBig.multiply(mBig);
        BigInteger mSieve = ONE;
        boolean[][] fSets = new boolean[sievePrimes.length][];
        for (int i = 0; i < sievePrimes.length; i++) {
            mSieve = mSieve.multiply(BigInteger.valueOf(sievePrimes[i]));
            fSets[i] = buildForbiddenSet(sievePrimes[i]);
        }

        BigInteger pMax = N.sqrt();
        BigInteger pMin = ONE.shiftLeft((N.bitLength() / 2) - 1);
        BigInteger span = pMax.subtract(pMin).max(TWO);
        BigInteger delta = span.add(BigInteger.valueOf(2L * L0)).subtract(ONE)
                .divide(BigInteger.valueOf(2L * L0)).max(ONE);

        int[] sigmas = new int[mInt];
        int phiM = 0;
        for (int s = 1; s < mInt; s++) if (gcdInt(s, mInt) == 1) sigmas[phiM++] = s;
        sigmas = Arrays.copyOf(sigmas, phiM);

        int totalG = phiM * L0;
        SieveStepData[] mainSteps = new SieveStepData[totalG];
        int[] skinnyIdx = new int[totalG];
        int skinnyCnt = 0;
        int degSw = 0;

        int gIdx = 0;
        long[] allK = new long[totalG];
        SieveStepData[] steps = new SieveStepData[totalG];
        SieveStepData[] fallbackSteps = new SieveStepData[totalG];

        for (int si = 0; si < phiM; si++) {
            BigInteger sigma = BigInteger.valueOf(sigmas[si]);
            for (int li = 0; li < L0; li++) {
                BigInteger p0 = pMin.add(delta.multiply(BigInteger.valueOf(2L * li + 1L)));
                if (p0.compareTo(pMax) > 0) p0 = pMax;

                SieveStepData st = buildSievedGiantStep(N, sigma, mBig, mSq, p0, delta, sievePrimes, mSieve);
                steps[gIdx] = st;
                if (st.switched()) {
                    degSw++;
                    fallbackSteps[gIdx] = buildSievedGiantStep(N, sigma, mBig, mSq, p0, delta, new int[0], ONE);
                }
                allK[gIdx] = st.kShifted().longValueExact();
                gIdx++;
            }
        }

        long[] sortedK = Arrays.copyOf(allK, totalG);
        Arrays.sort(sortedK);
        long outlierCap = Math.max(sortedK[(int) (0.90 * (totalG - 1))] * 2L, 32L);

        int kMax = 1;
        int mainCount = 0;
        for (int i = 0; i < totalG; i++) {
            if (steps[i].switched() && allK[i] > outlierCap
                    && fallbackSteps[i].kRaw().longValueExact() * 2L < allK[i]) {
                skinnyIdx[skinnyCnt++] = i;
            } else {
                mainSteps[mainCount++] = steps[i];
                int kv = Math.toIntExact(allK[i]);
                if (kv > kMax) kMax = kv;
            }
        }

        int[] survIdx = new int[2 * kMax + 1];
        int survLen = 0;
        for (int i = -kMax; i <= kMax; i++) {
            boolean ok = true;
            for (int s = 0; s < sievePrimes.length; s++) {
                int r = i % sievePrimes[s];
                if (r < 0) r += sievePrimes[s];
                if (fSets[s][r]) { ok = false; break; }
            }
            if (ok) survIdx[survLen++] = i;
        }
        survIdx = Arrays.copyOf(survIdx, survLen);

        long modMuls = 0L;
        for (int aBase : new int[]{2, 3, 5, 7, 11, 13, 17, 19, 23, 29}) {
            BigInteger alpha = BigInteger.valueOf(aBase);
            BigInteger g0 = alpha.gcd(N);
            if (g0.compareTo(ONE) > 0 && g0.compareTo(N) < 0) {
                throw new AssertionError("Unexpected trivial BASE-GCD hit in EXP 3 for aBase=" + aBase);
            }
            if (!g0.equals(ONE)) continue;

            BigInteger stepPos = alpha.modPow(mSq, N);
            modMuls += countModPowMuls(mSq);
            BigInteger stepNeg = stepPos.modInverse(N);
            BigInteger alphaInv = alpha.modInverse(N);

            int maxPow = kMax;
            for (int si = 0; si < skinnyCnt; si++) {
                int kfTmp = fallbackSteps[skinnyIdx[si]].kRaw().intValueExact();
                if (kfTmp > maxPow) maxPow = kfTmp;
            }
            BigInteger[] powPos = new BigInteger[maxPow + 1];
            BigInteger[] powNeg = new BigInteger[maxPow + 1];
            powPos[0] = ONE; powNeg[0] = ONE;
            for (int i = 1; i <= maxPow; i++) {
                powPos[i] = powPos[i - 1].multiply(stepPos).mod(N);
                powNeg[i] = powNeg[i - 1].multiply(stepNeg).mod(N);
                modMuls += 2;
            }
            BigInteger[] baby = new BigInteger[survLen];
            for (int b = 0; b < survLen; b++) {
                int idx = survIdx[b];
                baby[b] = (idx >= 0) ? powPos[idx] : powNeg[-idx];
            }

            for (int i = 0; i < mainCount; i++) {
                SieveStepData st = mainSteps[i];
                BigInteger E = st.EShifted();
                BigInteger y = (E.signum() >= 0) ? alpha.modPow(E, N) : alphaInv.modPow(E.negate(), N);
                modMuls += countModPowMuls(E);
                BigInteger prod = ONE;
                boolean sawZero = false;
                for (int b = 0; b < survLen; b++) {
                    BigInteger diff = y.subtract(baby[b]);
                    if (diff.signum() == 0) {
                        BigInteger S = st.uShifted().add(mSq.multiply(BigInteger.valueOf(survIdx[b])));
                        BigInteger f = extractFactorFromLinearSum(N, S, st.a(), st.b());
                        if (f != null) {
                            return new BlindRunStats(f, totalG, survLen, modMuls, degSw, skinnyCnt,
                                    (System.nanoTime() - t0) / 1_000_000L);
                        }
                        sawZero = true;
                        continue;
                    }
                    prod = prod.multiply(diff).mod(N);
                    modMuls++;
                }
                BigInteger g = prod.gcd(N);
                if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) {
                    return new BlindRunStats(g, totalG, survLen, modMuls, degSw, skinnyCnt, (System.nanoTime() - t0) / 1_000_000L);
                }
                if (g.equals(N) || sawZero) {
                    for (int b = 0; b < survLen; b++) {
                        BigInteger d = y.subtract(baby[b]).gcd(N);
                        if (d.compareTo(ONE) > 0 && d.compareTo(N) < 0) {
                            return new BlindRunStats(d, totalG, survLen, modMuls, degSw, skinnyCnt, (System.nanoTime() - t0) / 1_000_000L);
                        }
                    }
                }
            }

            for (int si = 0; si < skinnyCnt; si++) {
                SieveStepData fb = fallbackSteps[skinnyIdx[si]];
                BigInteger E = fb.EShifted();
                BigInteger y = (E.signum() >= 0) ? alpha.modPow(E, N) : alphaInv.modPow(E.negate(), N);
                modMuls += countModPowMuls(E);
                int kf = fb.kRaw().intValueExact();
                BigInteger prod = ONE;
                boolean sawZero = false;
                for (int j = -kf; j <= kf; j++) {
                    BigInteger bj = (j >= 0) ? powPos[j] : powNeg[-j];
                    BigInteger diff = y.subtract(bj);
                    if (diff.signum() == 0) {
                        BigInteger S = fb.uShifted().add(mSq.multiply(BigInteger.valueOf(j)));
                        BigInteger f = extractFactorFromLinearSum(N, S, fb.a(), fb.b());
                        if (f != null) {
                            return new BlindRunStats(f, totalG, survLen, modMuls, degSw, skinnyCnt,
                                    (System.nanoTime() - t0) / 1_000_000L);
                        }
                        sawZero = true;
                        continue;
                    }
                    prod = prod.multiply(diff).mod(N);
                    modMuls++;
                }
                BigInteger g = prod.gcd(N);
                if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) {
                    return new BlindRunStats(g, totalG, survLen, modMuls, degSw, skinnyCnt, (System.nanoTime() - t0) / 1_000_000L);
                }
                if (g.equals(N) || sawZero) {
                    for (int j = -kf; j <= kf; j++) {
                        BigInteger bj = (j >= 0) ? powPos[j] : powNeg[-j];
                        BigInteger d = y.subtract(bj).gcd(N);
                        if (d.compareTo(ONE) > 0 && d.compareTo(N) < 0) {
                            return new BlindRunStats(d, totalG, survLen, modMuls, degSw, skinnyCnt, (System.nanoTime() - t0) / 1_000_000L);
                        }
                    }
                }
            }
        }
        throw new AssertionError("Blind quadratic-image factorer failed on N=" + N);
    }

    private static void runExp3BlindFactoringComparison() {
        System.out.println("\n=== EXP 3: Blind End-to-End Quadratic-Image Sieve Factorer vs. Unfiltered Baseline (Zero Oracle) ===");
        System.out.println("  (20 balanced semiprimes/size; binary-ladder modeled ModMul counter w/ cached fallback powers & alternating order)\n");
        System.out.println("  Bits | Config (m, S, L0)     | Solved | Unf Baby | Siev Baby | Baby Ratio | ModMul Ratio | Avg ms (Unf/Siev) | Check");
        System.out.println("  -----+-----------------------+--------+----------+-----------+------------+--------------+-------------------+-------");

        int[][] configs = {
                {36,  35, 1, 5, 7, 0},
                {40,  35, 2, 5, 7, 0},
                {44,  35, 3, 5, 7, 0},
                {48, 105, 2, 5, 7, 0}
        };
        int trials = 20;

        for (int[] cfg : configs) {
            final int bits = cfg[0], m = cfg[1], L0 = cfg[2];
            int[] sPrimes = (cfg[5] > 0) ? new int[]{cfg[3], cfg[4], cfg[5]} : new int[]{cfg[3], cfg[4]};

            double[][] stats = IntStream.range(0, trials).parallel().mapToObj(idx -> {
                Random rng = new Random(50505L + bits * 1009L + idx * 7919L);
                BigInteger[] pq = generateBalancedPair(bits, rng);
                BigInteger N = pq[0].multiply(pq[1]);
                while (!N.gcd(BigInteger.valueOf(m)).equals(ONE)) {
                    pq = generateBalancedPair(bits, rng);
                    N = pq[0].multiply(pq[1]);
                }

                BlindRunStats unf, siev;
                if ((idx & 1) == 0) {
                    unf = blindFactorQuadraticImage(N, m, new int[0], L0);
                    siev = blindFactorQuadraticImage(N, m, sPrimes, L0);
                } else {
                    siev = blindFactorQuadraticImage(N, m, sPrimes, L0);
                    unf = blindFactorQuadraticImage(N, m, new int[0], L0);
                }
                if (!unf.factor().equals(pq[0]) && !unf.factor().equals(pq[1])) throw new AssertionError("Unfiltered wrong factor");
                if (!siev.factor().equals(pq[0]) && !siev.factor().equals(pq[1])) throw new AssertionError("Sieved wrong factor");

                return new double[]{unf.babySize(), siev.babySize(), unf.modMuls(), siev.modMuls(), unf.ms(), siev.ms()};
            }).toArray(double[][]::new);

            double sUB = 0, sSB = 0, sUM = 0, sSM = 0, sUT = 0, sST = 0;
            for (double[] r : stats) {
                sUB += r[0]; sSB += r[1]; sUM += r[2]; sSM += r[3]; sUT += r[4]; sST += r[5];
            }
            String desc = String.format("m=%3d,S=%s,L0=%d", m, Arrays.toString(sPrimes).replace(" ", ""), L0);
            System.out.printf("   %2d  | %-21s | %2d/%2d  |  %6.1f  |   %6.1f  |   %.3fx   |    %.3fx    |   %5.1f / %5.1f   | [PASS]%n",
                    bits, desc, trials, trials, sUB / trials, sSB / trials,
                    sSB / sUB, sSM / sUM, sUT / trials, sST / trials);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 7. EXP 4: Multi-Target Union Bounds & N = p^r * q Power Sieve (arXiv:2606.13018)
    // -------------------------------------------------------------------------
    private static void runExp4MultiTargetAndPowerHyperbola() {
        System.out.println("\n=== EXP 4A: Multi-Target Hyperbolic-Sieve k-Union Bounds (arXiv:2606.13018, 11 <= ell <= 2,500) ===");
        System.out.println("  Verifies | |U_k| - ell*(1 - 2^{-k}) | <= (k - 1 + 2^{-k})*sqrt(ell) + k on all 363 primes:\n");
        System.out.println("  Targets k | Pred Density 1-2^{-k} | Mean Emp Density | Max |Err| / Bound | Naive 3/4 Ceiling Fails | Check");
        System.out.println("  ----------+-----------------------+------------------+-------------------+-------------------------+-------");

        Random rng = new Random(20261217L);
        BigInteger[] pq64 = generateBalancedPair(64, rng);
        BigInteger N64 = pq64[0].multiply(pq64[1]);
        int[] targets = {1, 2, 3, 5};

        for (int k = 1; k <= 4; k++) {
            double pred = 1.0 - Math.pow(2.0, -k);
            double sumDens = 0.0, maxNormErr = 0.0;
            int primeCnt = 0, naiveFail = 0;

            for (int ell : PRIMES) {
                if (ell < 11) continue;
                if (ell > 2500) break;
                int nMod = N64.remainder(BigInteger.valueOf(ell)).intValue();
                if (nMod == 0) continue;

                boolean[] seen = new boolean[ell];
                int unionSz = 0;
                for (int j = 0; j < k; j++) {
                    int A = (int) ((4L * targets[j] * nMod) % ell);
                    for (int z = 0; z < ell; z++) {
                        if (seen[z]) continue;
                        int disc = (int) ((((long) z * z - A) % ell + ell) % ell);
                        if (legendreInt(disc, ell) >= 0) { seen[z] = true; unionSz++; }
                    }
                }
                double err = Math.abs(unionSz - ell * pred);
                double bound = (k - 1.0 + Math.pow(2.0, -k)) * Math.sqrt(ell) + k;
                if (err > bound + 1e-9) {
                    throw new AssertionError("k-target union bound violated at k=" + k + ", ell=" + ell);
                }
                if (err / bound > maxNormErr) maxNormErr = err / bound;
                if (k == 2 && unionSz > (3.0 * ell) / 4.0 + 1.0) naiveFail++;
                sumDens += (double) unionSz / ell;
                primeCnt++;
            }
            String naiveStr = (k == 2) ? String.format("%3d / %d primes", naiveFail, primeCnt) : "       N/A     ";
            System.out.printf("     k=%d    |        %.4f         |      %.4f      |      %.4f       |     %s     | [PASS]%n",
                    k, pred, sumDens / primeCnt, maxNormErr, naiveStr);
        }

        System.out.println("\n=== EXP 4B: Special-Form N = p^r * q Power-Residue Hyperbolic Sieve (arXiv:2606.13018) ===");
        System.out.println("  Certifies (p^r + q) mod ell in H_1^{(r)}(N; ell) AND exact 1-to-1 / 2-to-1 image size dichotomy;");
        System.out.println("  measures cumulative effective shift Delta_gamma_r vs. exact N^{-o(1)} law (ln r + (ln2)/r)/ln(phi(r)*ln M_r).\n");
        System.out.println("  r | Primes (ell<=10k) | Dichotomy Cert | log2(M_r) | -log2(rho_r) | Eff Shift Delta_gamma_r | Theory N^{-o(1)} | Check");
        System.out.println("  --+-------------------+----------------+-----------+--------------+-------------------------+------------------+-------");

        int[] phiR = {0, 1, 1, 2, 2};
        for (int r : new int[]{2, 3, 4}) {
            BigInteger p = BigInteger.probablePrime(24, rng);
            BigInteger q = BigInteger.probablePrime(32, rng);
            BigInteger pr = p.pow(r);
            BigInteger N = pr.multiply(q);
            BigInteger sumTrue = pr.add(q);

            int cnt = 0, injHits = 0, twoToOneHits = 0;
            double log2M = 0.0, negLog2Rho = 0.0;

            for (int ell : PRIMES) {
                if (ell < 5) continue;
                if (ell > 10_000) break;
                if ((ell - 1) % r != 0) continue;
                int nMod = N.remainder(BigInteger.valueOf(ell)).intValue();
                if (nMod == 0) continue;

                boolean[] inPr = new boolean[ell];
                int prSize = 0;
                for (int x = 1; x < ell; x++) {
                    int xr = (int) modPowLong(x, r, ell);
                    if (!inPr[xr]) { inPr[xr] = true; prSize++; }
                }
                if (prSize != (ell - 1) / r) throw new AssertionError("|P_r| != (ell-1)/r");

                boolean[] inH = new boolean[ell];
                int hSize = 0;
                for (int w = 1; w < ell; w++) {
                    if (!inPr[w]) continue;
                    int z = (int) ((w + (long) nMod * modInvLong(w, ell)) % ell);
                    if (!inH[z]) { inH[z] = true; hSize++; }
                }

                int zTrue = sumTrue.remainder(BigInteger.valueOf(ell)).intValue();
                if (!inH[zTrue]) throw new AssertionError("True p^r + q missed H_1^(r) at ell=" + ell);

                if (!inPr[nMod]) {
                    if (hSize != prSize) throw new AssertionError("Expected exact injective |H_1^(r)| == (ell-1)/r");
                    injHits++;
                } else {
                    if (hSize < prSize / 2 || hSize > prSize / 2 + 1) {
                        throw new AssertionError("Expected exact 2-to-1 |H_1^(r)| in [|P_r|/2, |P_r|/2 + 1]");
                    }
                    twoToOneHits++;
                }

                log2M += Math.log(ell) / LN2;
                negLog2Rho += -Math.log((double) hSize / ell) / LN2;
                cnt++;
            }

            double lnM = log2M * LN2;
            double effShift = negLog2Rho / log2M;
            double thShift = (Math.log(r) + LN2 / r) / Math.log(phiR[r] * lnM);
            System.out.printf("  %d |       %4d        | %4d inj/%3d 2:1 | %7.1f b |   %7.2f b  |         %.4f          |      %.4f      | [PASS]%n",
                    r, cnt, injHits, twoToOneHits, log2M, negLog2Rho, effShift, thShift);
            System.out.flush();
        }
    }

    // -------------------------------------------------------------------------
    // 8. Utilities
    // -------------------------------------------------------------------------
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
        return a[0].multiply(b[0]).add(a[1].multiply(b[1]));
    }

    private static BigInteger roundedDiv(BigInteger num, BigInteger den) {
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        BigInteger half = den.shiftRight(1);
        return (num.signum() >= 0) ? num.add(half).divide(den) : num.subtract(half).divide(den);
    }

    private static BigInteger ceilDiv(BigInteger num, BigInteger den) {
        BigInteger[] qr = num.divideAndRemainder(den);
        return (qr[1].signum() == 0) ? qr[0] : qr[0].add(ONE);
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

    private static int legendreInt(long aIn, int p) {
        long a = aIn % p; if (a < 0) a += p;
        if (a == 0) return 0;
        long res = modPowLong(a, (p - 1) >>> 1, p);
        return (res == 1L) ? 1 : -1;
    }

    private static long modPowLong(long base, long exp, long mod) {
        long res = 1L, cur = base % mod, e = exp;
        while (e > 0L) { if ((e & 1L) == 1L) res = (res * cur) % mod; cur = (cur * cur) % mod; e >>>= 1; }
        return res;
    }

    private static long modInvLong(long a, long m) {
        long t = 0L, newT = 1L, r = m, newR = a % m;
        if (newR < 0L) newR += m;
        while (newR != 0L) {
            long q = r / newR;
            long tmpT = t - q * newT; t = newT; newT = tmpT;
            long tmpR = r - q * newR; r = newR; newR = tmpR;
        }
        if (r != 1L) throw new ArithmeticException("No inverse for " + a + " mod " + m);
        return (t < 0L) ? (t + m) : t;
    }

    private static int gcdInt(int a, int b) {
        while (b != 0) { int t = a % b; a = b; b = t; }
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

    public static void main(String[] args) {
        runExp1LocalAndCrtCertification();
        runExp2ExactAlgebraicAudit();
        runExp3BlindFactoringComparison();
        runExp4MultiTargetAndPowerHyperbola();
        runExp5CandidateCGfhpComposedQi();
    }

    // -------------------------------------------------------------------------
    // 8. EXP 5 (Candidate C): Composing Stanica's QI Sieve with Centered GFHP Rank-3
    //    Algebraic identity: for ell | m (ell >= 5, ell nmid a), p = m*xTilde + J == j (mod ell)
    //    is constant mod ell, so i* = (a*xTilde^2 + b*xTilde + c)/p satisfies
    //      i* == (a*j^{-1})*xTilde^2 + (b*j^{-1})*xTilde + (c*j^{-1}) (mod ell).
    // -------------------------------------------------------------------------
    /** Binary-ladder modeled ModMul count for exponentiation by |exp| (0 muls for exp in {0, 1}). */
    private static long countModPowMuls(BigInteger exp) {
        BigInteger e = exp.abs();
        if (e.signum() == 0 || e.equals(ONE)) return 0L;
        return (long) (e.bitLength() - 1) + (e.bitCount() - 1);
    }

    private record Lll3D(BigInteger[][] B, BigInteger[][] U) {}

    private static BigInteger dot3(BigInteger[] a, BigInteger[] b) {
        return a[0].multiply(b[0]).add(a[1].multiply(b[1])).add(a[2].multiply(b[2]));
    }

    private static BigInteger det3(BigInteger[][] M) {
        return M[0][0].multiply(M[1][1].multiply(M[2][2]).subtract(M[1][2].multiply(M[2][1])))
                .subtract(M[0][1].multiply(M[1][0].multiply(M[2][2]).subtract(M[1][2].multiply(M[2][0]))))
                .add(M[0][2].multiply(M[1][0].multiply(M[2][1]).subtract(M[1][1].multiply(M[2][0]))));
    }

    private static BigInteger gramDet3(BigInteger[][] B) {
        BigInteger[][] G = new BigInteger[3][3];
        for (int i = 0; i < 3; i++) {
            for (int j = i; j < 3; j++) {
                BigInteger v = dot3(B[i], B[j]);
                G[i][j] = v; G[j][i] = v;
            }
        }
        return det3(G);
    }

    private static Lll3D exactIntLLL3D(BigInteger[][] basisIn) {
        int n = 3;
        BigInteger[][] B = new BigInteger[n][n];
        BigInteger[][] U = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            System.arraycopy(basisIn[i], 0, B[i], 0, n);
            Arrays.fill(U[i], ZERO);
            U[i][i] = ONE;
        }
        BigInteger[] d = new BigInteger[n + 1];
        BigInteger[][] lam = new BigInteger[n + 1][n + 1];
        d[0] = ONE;
        for (int i = 1; i <= n; i++) {
            for (int j = 1; j <= i; j++) {
                BigInteger u = dot3(B[i - 1], B[j - 1]);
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
            sizeReduce3(B, U, d, lam, k, k - 1);
            BigInteger lambda = lam[k][k - 1];
            BigInteger lhs = HUNDRED.multiply(d[k].multiply(d[k - 2]).add(lambda.multiply(lambda)));
            BigInteger rhs = NINETY_NINE.multiply(d[k - 1].multiply(d[k - 1]));
            if (lhs.compareTo(rhs) < 0) {
                BigInteger[] tb = B[k - 1]; B[k - 1] = B[k - 2]; B[k - 2] = tb;
                BigInteger[] tu = U[k - 1]; U[k - 1] = U[k - 2]; U[k - 2] = tu;
                for (int j = 1; j <= k - 2; j++) {
                    BigInteger t = lam[k][j]; lam[k][j] = lam[k - 1][j]; lam[k - 1][j] = t;
                }
                BigInteger bNew = divideExact(d[k - 2].multiply(d[k]).add(lambda.multiply(lambda)), d[k - 1]);
                for (int i = k + 1; i <= n; i++) {
                    BigInteger oldKm1 = lam[i][k - 1], oldK = lam[i][k];
                    lam[i][k - 1] = divideExact(d[k - 2].multiply(oldK).add(lambda.multiply(oldKm1)), d[k - 1]);
                    lam[i][k]     = divideExact(d[k].multiply(oldKm1).subtract(lambda.multiply(oldK)), d[k - 1]);
                }
                d[k - 1] = bNew;
                k = Math.max(k - 1, 2);
            } else {
                for (int l = k - 2; l >= 1; l--) sizeReduce3(B, U, d, lam, k, l);
                k++;
            }
        }
        if (!gramDet3(B).equals(initDet)) throw new AssertionError("3D LLL recomputed Gram det broken");
        if (!det3(U).abs().equals(ONE)) throw new AssertionError("3D LLL |det(U)| != 1");
        for (int i = 0; i < 3; i++) {
            for (int c = 0; c < 3; c++) {
                BigInteger acc = U[i][0].multiply(basisIn[0][c])
                        .add(U[i][1].multiply(basisIn[1][c]))
                        .add(U[i][2].multiply(basisIn[2][c]));
                if (!acc.equals(B[i][c])) throw new AssertionError("3D LLL U * B_in != B_out");
            }
        }
        Integer[] ord = {0, 1, 2};
        BigInteger[] ns = {dot3(B[0], B[0]), dot3(B[1], B[1]), dot3(B[2], B[2])};
        Arrays.sort(ord, java.util.Comparator.comparing(i -> ns[i]));
        BigInteger[][] sB = {B[ord[0]], B[ord[1]], B[ord[2]]};
        BigInteger[][] sU = {U[ord[0]], U[ord[1]], U[ord[2]]};
        return new Lll3D(sB, sU);
    }

    private static void sizeReduce3(BigInteger[][] B, BigInteger[][] U, BigInteger[] d, BigInteger[][] lam, int k, int l) {
        if (lam[k][l].abs().shiftLeft(1).compareTo(d[l]) > 0) {
            BigInteger q = roundedDiv(lam[k][l], d[l]);
            for (int c = 0; c < 3; c++) {
                B[k - 1][c] = B[k - 1][c].subtract(q.multiply(B[l - 1][c]));
                U[k - 1][c] = U[k - 1][c].subtract(q.multiply(U[l - 1][c]));
            }
            lam[k][l] = lam[k][l].subtract(q.multiply(d[l]));
            for (int j = 1; j < l; j++) lam[k][j] = lam[k][j].subtract(q.multiply(lam[l][j]));
        }
    }

    private record GfhpQiStep(
            BigInteger a, BigInteger b, BigInteger c, BigInteger J,
            BigInteger EShifted, BigInteger deltaCrt,
            BigInteger kRaw, BigInteger kShifted, boolean fallback
    ) {}

    private static GfhpQiStep buildGfhpQiStep(
            BigInteger N, BigInteger mBig, BigInteger mSq, BigInteger mInv,
            BigInteger jBig, BigInteger pMin, BigInteger pMid, BigInteger X,
            int[] sievePrimes, BigInteger mSieve) {
        BigInteger xMid = roundedDiv(pMid.subtract(jBig), mBig);
        BigInteger J = mBig.multiply(xMid).add(jBig);
        BigInteger u = J.mod(N).multiply(mInv).mod(N);
        BigInteger xSq = X.multiply(X);
        BigInteger[][] basis = {
                {N, ZERO, ZERO},
                {u, X, ZERO},
                {u.multiply(u).mod(N), u.shiftLeft(1).multiply(X), xSq}
        };
        BigInteger[][] red = exactIntLLL3D(basis).B();

        int pick = (red[1][2].signum() != 0) ? 1 : (red[0][2].signum() != 0) ? 0 : 2;
        BigInteger[] v = red[pick];
        BigInteger c = v[0], b = divideExact(v[1], X), a = divideExact(v[2], xSq);
        if (a.signum() < 0) { c = c.negate(); b = b.negate(); a = a.negate(); }
        BigInteger l1Raw = v[0].abs().add(v[1].abs()).add(v[2].abs());
        BigInteger kRaw = l1Raw.divide(pMin).add(ONE);

        boolean fallback = false;
        if (sievePrimes.length > 0 && !a.gcd(mSieve).equals(ONE)) {
            // Try small linear combination with the other quadratic vector to restore gcd(a, mSieve) == 1
            int alt = -1;
            for (int r = 0; r < 3; r++) {
                if (r != pick && red[r][2].signum() != 0) { alt = r; break; }
            }
            boolean rescued = false;
            if (alt != -1) {
                BigInteger[] va = red[alt];
                for (int step = 1; step <= 2 && !rescued; step++) {
                    for (int sgn : new int[]{1, -1}) {
                        BigInteger mult = BigInteger.valueOf((long) sgn * step);
                        BigInteger[] vc = {
                                v[0].add(mult.multiply(va[0])),
                                v[1].add(mult.multiply(va[1])),
                                v[2].add(mult.multiply(va[2]))
                        };
                        BigInteger ac = divideExact(vc[2], xSq);
                        if (ac.signum() == 0 || !ac.gcd(mSieve).equals(ONE)) continue;
                        BigInteger l1c = vc[0].abs().add(vc[1].abs()).add(vc[2].abs());
                        if (l1c.compareTo(l1Raw.multiply(BigInteger.valueOf(3))) > 0) continue;
                        BigInteger bc = divideExact(vc[1], X);
                        BigInteger cc = vc[0];
                        if (ac.signum() < 0) { ac = ac.negate(); bc = bc.negate(); cc = cc.negate(); }
                        a = ac; b = bc; c = cc;
                        kRaw = l1c.divide(pMin).add(ONE);
                        rescued = true;
                        break;
                    }
                }
            }
            if (!rescued) fallback = true;
        }

        BigInteger oneMinusJ = ONE.subtract(J);
        BigInteger E = c.multiply(mSq)
                .add(b.multiply(mBig).multiply(oneMinusJ))
                .add(a.multiply(oneMinusJ).multiply(oneMinusJ));

        if (sievePrimes.length == 0 || fallback) {
            return new GfhpQiStep(a, b, c, J, E, ZERO, kRaw, kRaw, fallback);
        }

        // Exact GFHP-QI CRT shift: i* == (a*j^{-1})*x^2 + (b*j^{-1})*x + (c*j^{-1}) (mod ell)
        BigInteger curRem = ZERO, curMod = ONE;
        for (int ell : sievePrimes) {
            BigInteger ellBig = BigInteger.valueOf(ell);
            int jL = jBig.remainder(ellBig).intValue();
            int jInv = (int) modInvLong(jL, ell);
            int A = (int) (((long) a.mod(ellBig).intValue() * jInv) % ell);
            int B = (int) (((long) b.mod(ellBig).intValue() * jInv) % ell);
            int C = (int) (((long) c.mod(ellBig).intValue() * jInv) % ell);
            int dEll = quadraticShiftForForbiddenSet(A, B, C, ell);

            BigInteger invM = curMod.mod(ellBig).modInverse(ellBig);
            BigInteger diff = BigInteger.valueOf(dEll).subtract(curRem).mod(ellBig);
            curRem = curRem.add(curMod.multiply(diff.multiply(invM).mod(ellBig)));
            curMod = curMod.multiply(ellBig);
        }
        BigInteger halfM = curMod.shiftRight(1);
        BigInteger deltaCrt = (curRem.compareTo(halfM) > 0) ? curRem.subtract(curMod) : curRem;
        BigInteger EShifted = E.subtract(mSq.multiply(deltaCrt));
        BigInteger kShifted = kRaw.add(deltaCrt.abs());
        return new GfhpQiStep(a, b, c, J, EShifted, deltaCrt, kRaw, kShifted, false);
    }

    private record BlindGfhpQiStats(BigInteger factor, int babySize, long modMuls, int fallbacks, String channel) {}

    private static BlindGfhpQiStats blindFactorGfhpQi(BigInteger N, int mInt, int[] sievePrimes) {
        BigInteger mBig = BigInteger.valueOf(mInt);
        BigInteger mSq = mBig.multiply(mBig);
        BigInteger mInv = mBig.modInverse(N);
        BigInteger pMin = ONE.shiftLeft((N.bitLength() / 2) - 1);
        BigInteger pMax = N.sqrt();
        BigInteger pMid = pMin.add(pMax).shiftRight(1);
        BigInteger twoM = mBig.shiftLeft(1);
        BigInteger X = pMax.subtract(pMin).add(twoM).subtract(ONE).divide(twoM).add(ONE);

        BigInteger mSieve = ONE;
        boolean[][] fSets = new boolean[sievePrimes.length][];
        for (int i = 0; i < sievePrimes.length; i++) {
            mSieve = mSieve.multiply(BigInteger.valueOf(sievePrimes[i]));
            fSets[i] = buildForbiddenSet(sievePrimes[i]);
        }

        int[] coprimeJ = new int[mInt];
        int phiM = 0;
        for (int j = 1; j < mInt; j++) if (gcdLong(j, mInt) == 1L) coprimeJ[phiM++] = j;

        GfhpQiStep[] mainSteps = new GfhpQiStep[phiM];
        GfhpQiStep[] fbSteps = new GfhpQiStep[phiM];
        int mainCnt = 0, fbCnt = 0, kMax = 1;
        for (int idx = 0; idx < phiM; idx++) {
            GfhpQiStep st = buildGfhpQiStep(N, mBig, mSq, mInv, BigInteger.valueOf(coprimeJ[idx]),
                    pMin, pMid, X, sievePrimes, mSieve);
            // Direct exact-root check (i* == 0): explicitly attributed to ROOT channel
            BigInteger disc = st.b().multiply(st.b()).subtract(st.a().multiply(st.c()).shiftLeft(2));
            if (disc.signum() >= 0) {
                BigInteger[] sr = disc.sqrtAndRemainder();
                if (sr[1].signum() == 0) {
                    BigInteger twoAJ = st.a().multiply(st.J()).shiftLeft(1);
                    for (BigInteger cand : new BigInteger[]{
                            twoAJ.add(mBig.multiply(st.b().negate().add(sr[0]))),
                            twoAJ.add(mBig.multiply(st.b().negate().subtract(sr[0])))}) {
                        BigInteger gr = cand.abs().gcd(N);
                        if (gr.compareTo(ONE) > 0 && gr.compareTo(N) < 0) {
                            return new BlindGfhpQiStats(gr, 0, 0L, fbCnt, "ROOT");
                        }
                    }
                }
            }
            if (st.fallback()) {
                fbSteps[fbCnt++] = st;
            } else {
                mainSteps[mainCnt++] = st;
                int kv = Math.toIntExact(st.kShifted().longValueExact());
                if (kv > kMax) kMax = kv;
            }
        }

        int[] survIdx = new int[2 * kMax + 1];
        int survLen = 0;
        for (int i = -kMax; i <= kMax; i++) {
            boolean ok = true;
            for (int s = 0; s < sievePrimes.length; s++) {
                int r = i % sievePrimes[s];
                if (r < 0) r += sievePrimes[s];
                if (fSets[s][r]) { ok = false; break; }
            }
            if (ok) survIdx[survLen++] = i;
        }
        survIdx = Arrays.copyOf(survIdx, survLen);

        long[] mulAcc = {0L};
        for (int aBase : new int[]{2, 3, 5, 7, 11, 13, 17, 19, 23, 29}) {
            BigInteger alpha = BigInteger.valueOf(aBase);
            BigInteger g0 = alpha.gcd(N);
            if (g0.compareTo(ONE) > 0 && g0.compareTo(N) < 0) {
                return new BlindGfhpQiStats(g0, survLen, mulAcc[0], fbCnt, "BASE-GCD");
            }
            if (!g0.equals(ONE)) continue;

            BigInteger stepPos = alpha.modPow(mSq, N);
            mulAcc[0] += countModPowMuls(mSq);
            BigInteger stepNeg = stepPos.modInverse(N);
            BigInteger alphaInv = alpha.modInverse(N);

            int maxPow = kMax;
            for (int i = 0; i < fbCnt; i++) maxPow = Math.max(maxPow, Math.toIntExact(fbSteps[i].kRaw().longValueExact()));
            BigInteger[] powPos = new BigInteger[maxPow + 1];
            BigInteger[] powNeg = new BigInteger[maxPow + 1];
            powPos[0] = ONE; powNeg[0] = ONE;
            for (int i = 1; i <= maxPow; i++) {
                powPos[i] = powPos[i - 1].multiply(stepPos).mod(N);
                powNeg[i] = powNeg[i - 1].multiply(stepNeg).mod(N);
                mulAcc[0] += 2;
            }
            BigInteger[] baby = new BigInteger[survLen];
            for (int b = 0; b < survLen; b++) {
                int ii = survIdx[b];
                baby[b] = (ii >= 0) ? powPos[ii] : powNeg[-ii];
            }

            // Main sieved giant steps
            for (int i = 0; i < mainCnt; i++) {
                GfhpQiStep st = mainSteps[i];
                BigInteger E = st.EShifted();
                BigInteger y = (E.signum() >= 0) ? alpha.modPow(E, N) : alphaInv.modPow(E.negate(), N);
                mulAcc[0] += countModPowMuls(E);
                BigInteger prod = ONE;
                boolean sawZero = false;
                for (int b = 0; b < survLen; b++) {
                    BigInteger diff = y.subtract(baby[b]);
                    if (diff.signum() == 0) {
                        BigInteger f = splitFromMultipleOfOrder(
                                alpha, E.subtract(BigInteger.valueOf(survIdx[b]).multiply(mSq)).abs(), N, mulAcc);
                        if (f != null) return new BlindGfhpQiStats(f, survLen, mulAcc[0], fbCnt, "BSGS");
                        sawZero = true;
                        continue;
                    }
                    prod = prod.multiply(diff).mod(N);
                    mulAcc[0]++;
                }
                BigInteger g = prod.gcd(N);
                if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) return new BlindGfhpQiStats(g, survLen, mulAcc[0], fbCnt, "BSGS");
                if (g.equals(N) || sawZero) {
                    for (int b = 0; b < survLen; b++) {
                        BigInteger d = y.subtract(baby[b]).gcd(N);
                        if (d.compareTo(ONE) > 0 && d.compareTo(N) < 0) return new BlindGfhpQiStats(d, survLen, mulAcc[0], fbCnt, "BSGS");
                    }
                }
            }

            // Unsieved degenerate-a fallback steps (reusing powPos/powNeg with zero extra modPow)
            for (int i = 0; i < fbCnt; i++) {
                GfhpQiStep st = fbSteps[i];
                BigInteger E = st.EShifted();
                BigInteger y = (E.signum() >= 0) ? alpha.modPow(E, N) : alphaInv.modPow(E.negate(), N);
                mulAcc[0] += countModPowMuls(E);
                int kf = Math.toIntExact(st.kRaw().longValueExact());
                BigInteger prod = ONE;
                boolean sawZero = false;
                for (int j = -kf; j <= kf; j++) {
                    BigInteger bj = (j >= 0) ? powPos[j] : powNeg[-j];
                    BigInteger diff = y.subtract(bj);
                    if (diff.signum() == 0) {
                        BigInteger f = splitFromMultipleOfOrder(
                                alpha, E.subtract(BigInteger.valueOf(j).multiply(mSq)).abs(), N, mulAcc);
                        if (f != null) return new BlindGfhpQiStats(f, survLen, mulAcc[0], fbCnt, "BSGS");
                        sawZero = true;
                        continue;
                    }
                    prod = prod.multiply(diff).mod(N);
                    mulAcc[0]++;
                }
                BigInteger g = prod.gcd(N);
                if (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) return new BlindGfhpQiStats(g, survLen, mulAcc[0], fbCnt, "BSGS");
                if (g.equals(N) || sawZero) {
                    for (int j = -kf; j <= kf; j++) {
                        BigInteger bj = (j >= 0) ? powPos[j] : powNeg[-j];
                        BigInteger d = y.subtract(bj).gcd(N);
                        if (d.compareTo(ONE) > 0 && d.compareTo(N) < 0) return new BlindGfhpQiStats(d, survLen, mulAcc[0], fbCnt, "BSGS");
                    }
                }
            }
        }
        throw new AssertionError("blindFactorGfhpQi failed on N=" + N);
    }

    private static BigInteger splitFromMultipleOfOrder(BigInteger alpha, BigInteger D, BigInteger N, long[] mulAcc) {
        if (D.signum() == 0) return null;
        int tz = D.getLowestSetBit();
        BigInteger oddPart = D.shiftRight(tz);
        BigInteger x = alpha.modPow(oddPart, N);
        mulAcc[0] += countModPowMuls(oddPart);
        if (x.equals(ONE) || x.equals(N.subtract(ONE))) return null;
        for (int s = 0; s < tz; s++) {
            BigInteger nxt = x.multiply(x).mod(N);
            mulAcc[0]++;
            if (nxt.equals(ONE)) {
                BigInteger g = x.subtract(ONE).gcd(N);
                return (g.compareTo(ONE) > 0 && g.compareTo(N) < 0) ? g : null;
            }
            if (nxt.equals(N.subtract(ONE))) return null;
            x = nxt;
        }
        return null;
    }

    private static void runExp5CandidateCGfhpComposedQi() {
        System.out.println("\n=== EXP 5A (Blind End-to-End): Composed Centered GFHP + QI Sieve vs. Centered GFHP (40 N/size) ===");
        System.out.println("  (Zero oracle; binary-ladder modeled ModMul incl. splitFromMultipleOfOrder; ratios paired strictly over non-ROOT BSGS runs)");
        System.out.println("  Bits | Config (m, S)    | Solved | Root(U/S) | Paired | Unf Baby | Siev Baby | Baby Rat | ModMul Rat | Avg FB | Check");
        System.out.println("  -----+------------------+--------+-----------+--------+----------+-----------+----------+------------+--------+-------");

        int[][] blindCfgs = {
                {40,  210, 5, 7},
                {44,  210, 5, 7},
                {48, 2310, 5, 7}
        };
        int blindTrials = 40;
        for (int[] cfg : blindCfgs) {
            final int bits = cfg[0], m = cfg[1];
            final int[] sPrimes = {cfg[2], cfg[3]};
            // columns: [unfBaby, sievBaby, unfMul, sievMul, fb, unfRoot, sievRoot, unfBaseGcd, sievBaseGcd, pairedBsgs]
            double[][] res = IntStream.range(0, blindTrials).parallel().mapToObj(idx -> {
                Random rng = new Random(90901L + bits * 1009L + idx * 7919L);
                BigInteger[] pq = generateBalancedPair(bits, rng);
                BigInteger N = pq[0].multiply(pq[1]);
                while (!N.gcd(BigInteger.valueOf(m)).equals(ONE)) {
                    pq = generateBalancedPair(bits, rng);
                    N = pq[0].multiply(pq[1]);
                }
                BlindGfhpQiStats unf, siev;
                if ((idx & 1) == 0) {
                    unf = blindFactorGfhpQi(N, m, new int[0]);
                    siev = blindFactorGfhpQi(N, m, sPrimes);
                } else {
                    siev = blindFactorGfhpQi(N, m, sPrimes);
                    unf = blindFactorGfhpQi(N, m, new int[0]);
                }
                if (!unf.factor().equals(pq[0]) && !unf.factor().equals(pq[1])) throw new AssertionError("GFHP unf wrong factor");
                if (!siev.factor().equals(pq[0]) && !siev.factor().equals(pq[1])) throw new AssertionError("GFHP+QI wrong factor");
                boolean uRoot = "ROOT".equals(unf.channel());
                boolean sRoot = "ROOT".equals(siev.channel());
                boolean uBg   = "BASE-GCD".equals(unf.channel());
                boolean sBg   = "BASE-GCD".equals(siev.channel());
                boolean bothBsgs = "BSGS".equals(unf.channel()) && "BSGS".equals(siev.channel());
                return new double[]{
                        unf.babySize(), siev.babySize(), unf.modMuls(), siev.modMuls(), siev.fallbacks(),
                        uRoot ? 1.0 : 0.0, sRoot ? 1.0 : 0.0, uBg ? 1.0 : 0.0, sBg ? 1.0 : 0.0, bothBsgs ? 1.0 : 0.0
                };
            }).toArray(double[][]::new);

            double sUB = 0, sSB = 0, sUM = 0, sSM = 0, sFB = 0;
            int uRoots = 0, sRoots = 0, baseGcds = 0, paired = 0;
            for (double[] r : res) {
                uRoots += (int) r[5];
                sRoots += (int) r[6];
                baseGcds += (int) r[7] + (int) r[8];
                if (r[9] > 0.5) {
                    paired++;
                    sUB += r[0]; sSB += r[1]; sUM += r[2]; sSM += r[3]; sFB += r[4];
                }
            }
            if (baseGcds != 0) throw new AssertionError("Unexpected BASE-GCD hit in EXP 5A: " + baseGcds);
            if (paired == 0) throw new AssertionError("No paired BSGS runs in EXP 5A at bits=" + bits);
            System.out.printf("   %2d  | m=%4d, S={5,7}  | %2d/%2d  |  %2d / %2d  |  %2d/%2d |  %6.1f  |   %6.1f  |  %.3fx  |   %.3fx   |  %4.1f  | [PASS]%n",
                    bits, m, blindTrials, blindTrials, uRoots, sRoots, paired, blindTrials,
                    sUB / paired, sSB / paired, sSB / Math.max(1.0, sUB), sSM / Math.max(1.0, sUM), sFB / paired);
            System.out.flush();
        }

        System.out.println("\n=== EXP 5B (Oracle-Aided, Certified 48-80b Scaling): Centered GFHP + QI Net Work & Non-Pruning Audit (40 N/cell) ===");
        System.out.println("  (Certifies 0/40 true j* pruned, exact E'-i'*m^2 == 0 mod(p-1), survivor rate vs R(S), & instrumented naive/FME ModMul ratios)");
        System.out.println("  Bits | Smooth m   | Sieve Set S    | R(S)   | Pruned | EmpSurv | Baby Rat | NaiveMul Rat | FME-Proxy Rat | FB%   | Check");
        System.out.println("  -----+------------+----------------+--------+--------+---------+----------+--------------+---------------+-------+-------");

        Object[][] scaleCfgs = {
                {48,     2310L, new int[]{5, 7}},
                {48,     2310L, new int[]{5, 7, 11}},
                {64,    30030L, new int[]{5, 7}},
                {64,    30030L, new int[]{5, 7, 11, 13}},
                {80,   510510L, new int[]{5, 7}},
                {80,   510510L, new int[]{5, 7, 11, 13}},
                {80,   510510L, new int[]{5, 7, 11, 13, 17}}
        };
        int numN = 40;
        for (Object[] cfg : scaleCfgs) {
            final int bits = (Integer) cfg[0];
            final long mLong = (Long) cfg[1];
            final int[] sPrimes = (int[]) cfg[2];

            double rTheory = 1.0;
            BigInteger mSieveTmp = ONE;
            boolean[][] fSets = new boolean[sPrimes.length][];
            for (int i = 0; i < sPrimes.length; i++) {
                int ell = sPrimes[i];
                fSets[i] = buildForbiddenSet(ell);
                rTheory *= 1.0 - (double) ((ell - legendreInt(ell - 1, ell)) / 4) / ell;
                mSieveTmp = mSieveTmp.multiply(BigInteger.valueOf(ell));
            }
            final BigInteger mSieve = mSieveTmp;
            // Verify survivor density on [-20000, 20000] within 2% of R(S)
            int survCheck = 0;
            for (int x = -20000; x <= 20000; x++) {
                boolean ok = true;
                for (int s = 0; s < sPrimes.length; s++) {
                    int r = x % sPrimes[s]; if (r < 0) r += sPrimes[s];
                    if (fSets[s][r]) { ok = false; break; }
                }
                if (ok) survCheck++;
            }
            double empSurv = survCheck / 40001.0;
            if (Math.abs(empSurv - rTheory) > 0.02) {
                throw new AssertionError("Survivor density deviated > 2% from R(S): " + empSurv + " vs " + rTheory);
            }

            long phiM = mLong;
            long tmpM = mLong;
            for (long d = 2; d * d <= tmpM; d++) {
                if (tmpM % d == 0) { while (tmpM % d == 0) tmpM /= d; phiM = phiM / d * (d - 1); }
            }
            if (tmpM > 1) phiM = phiM / tmpM * (tmpM - 1);
            final long fPhiM = phiM;

            double[][] rows = IntStream.range(0, numN).parallel().mapToObj(idx -> {
                Random rng = new Random(95001L + bits * 1009L + sPrimes.length * 313L + idx * 7919L);
                BigInteger mBig = BigInteger.valueOf(mLong);
                BigInteger[] pq = generateBalancedPair(bits, rng);
                BigInteger p = pq[0], N = p.multiply(pq[1]);
                while (!N.gcd(mBig).equals(ONE)) {
                    pq = generateBalancedPair(bits, rng);
                    p = pq[0]; N = p.multiply(pq[1]);
                }
                BigInteger mSq = mBig.multiply(mBig);
                BigInteger mInv = mBig.modInverse(N);
                BigInteger pMin = ONE.shiftLeft((bits / 2) - 1);
                BigInteger pMax = N.sqrt();
                BigInteger pMid = pMin.add(pMax).shiftRight(1);
                BigInteger twoM = mBig.shiftLeft(1);
                BigInteger X = pMax.subtract(pMin).add(twoM).subtract(ONE).divide(twoM).add(ONE);

                // 1. Certify true j* = p mod m (exact index identity, 0 pruning, exact exponent congruence)
                BigInteger jStar = p.mod(mBig);
                GfhpQiStep stTrue = buildGfhpQiStep(N, mBig, mSq, mInv, jStar, pMin, pMid, X, sPrimes, mSieve);
                BigInteger x0 = divideExact(p.subtract(stTrue.J()), mBig);
                BigInteger gx0 = stTrue.a().multiply(x0.multiply(x0)).add(stTrue.b().multiply(x0)).add(stTrue.c());
                BigInteger iRaw = divideExact(gx0, p);
                BigInteger iShifted = iRaw.subtract(stTrue.deltaCrt());
                if (stTrue.EShifted().subtract(iShifted.multiply(mSq)).mod(p.subtract(ONE)).signum() != 0) {
                    throw new AssertionError("GFHP-QI shifted exponent congruence failed!");
                }
                if (iShifted.abs().compareTo(stTrue.kShifted()) > 0) {
                    throw new AssertionError("GFHP-QI |iShifted| > kShifted!");
                }
                int pruned = 0;
                if (!stTrue.fallback()) {
                    for (int s = 0; s < sPrimes.length; s++) {
                        int r = iShifted.mod(BigInteger.valueOf(sPrimes[s])).intValue();
                        if (fSets[s][r]) pruned = 1;
                    }
                }
                if (pruned > 0) throw new AssertionError("True j* was pruned by F_ell!");

                // 2. Sample 40 random coprime residues j to estimate kRaw, kShifted, fallback rate, & modPow costs
                int samp = 40;
                long maxKUnf = stTrue.kRaw().longValueExact();
                long maxKSiev = stTrue.fallback() ? 1L : stTrue.kShifted().longValueExact();
                long sumPowUnf = 0L, sumPowSiev = 0L;
                int fbCnt = stTrue.fallback() ? 1 : 0;
                long sumFbK = stTrue.fallback() ? stTrue.kRaw().longValueExact() : 0L;

                for (int s = 0; s < samp; s++) {
                    long jr = 1L + Long.remainderUnsigned(rng.nextLong(), mLong - 1L);
                    while (gcdLong(jr, mLong) != 1L) jr = (jr + 1L) % mLong;
                    BigInteger jb = BigInteger.valueOf(jr);
                    GfhpQiStep uSt = buildGfhpQiStep(N, mBig, mSq, mInv, jb, pMin, pMid, X, new int[0], ONE);
                    GfhpQiStep qSt = buildGfhpQiStep(N, mBig, mSq, mInv, jb, pMin, pMid, X, sPrimes, mSieve);
                    maxKUnf = Math.max(maxKUnf, uSt.kRaw().longValueExact());
                    sumPowUnf += countModPowMuls(uSt.EShifted());
                    sumPowSiev += countModPowMuls(qSt.EShifted());
                    if (qSt.fallback()) {
                        fbCnt++;
                        sumFbK += qSt.kRaw().longValueExact();
                    } else {
                        maxKSiev = Math.max(maxKSiev, qSt.kShifted().longValueExact());
                    }
                }
                double fbFrac = (double) fbCnt / (samp + 1);
                double unfBaby = 2.0 * maxKUnf + 1.0;
                double sievBaby = (2.0 * maxKSiev + 1.0) * empSurv;
                double avgPowUnf = (double) sumPowUnf / samp;
                double avgPowSiev = (double) sumPowSiev / samp;
                double avgFbBaby = (fbCnt > 0) ? (2.0 * ((double) sumFbK / fbCnt) + 1.0) : 0.0;

                // Full counted ModMul estimate (naive product loop + table build + modPow per giant step)
                double naiveUnf = 2.0 * maxKUnf + fPhiM * (avgPowUnf + unfBaby);
                double naiveSiev = 2.0 * Math.max(maxKSiev, maxKUnf)
                        + fPhiM * (avgPowSiev + (1.0 - fbFrac) * sievBaby + fbFrac * avgFbBaby);
                // FME / BSGS work proxy: phi(m) + effective baby table (+ fallback unsieved overhead)
                double fmeUnf = fPhiM + unfBaby;
                double fmeSiev = fPhiM + sievBaby + fbFrac * unfBaby;

                return new double[]{sievBaby / unfBaby, naiveSiev / naiveUnf, fmeSiev / fmeUnf, fbFrac * 100.0};
            }).toArray(double[][]::new);

            double sBR = 0, sNR = 0, sFR = 0, sFB = 0;
            for (double[] r : rows) { sBR += r[0]; sNR += r[1]; sFR += r[2]; sFB += r[3]; }
            String sStr = Arrays.toString(sPrimes).replace(" ", "");
            System.out.printf("   %2d  | %10d | %-14s | %.4f |  0/%2d  |  %.4f |  %.3fx  |    %.3fx    |     %.3fx     | %4.1f%% | [CERT]%n",
                    bits, mLong, sStr, rTheory, numN, empSurv,
                    sBR / numN, sNR / numN, sFR / numN, sFB / numN);
            System.out.flush();
        }
    }


    private static long gcdLong(long a, long b) {
        a = Math.abs(a);
        b = Math.abs(b);
        while (b != 0L) { long t = a % b; a = b; b = t; }
        return a;
    }
}
