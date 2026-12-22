import java.math.BigInteger;
import java.util.Arrays;
import java.util.HashMap;
import java.util.Map;
import java.util.Random;

/**
 * SoftHomRegevProbe (JDK 21+, tested on JDK 27)
 *
 * Wildcard 3 fast falsification prototype:
 *   - Self-tests: primitive Jacobi symbol vs. Euler criterion & exact integral LLL.
 *   - Probe 1A: Subgroup-residue mutual information I(phi(a^s mod N); s mod m)
 *               and chi-squared z-scores across 6 classical projections on 62-bit N.
 *   - Probe 1B: Direct HGJ representation-pair correlation on y1 * y2 == a^{p+q} mod N.
 *   - Probe 2:  Exact Regev lattice L construction (BSGS + Euclidean kernel + exact LLL)
 *               on 28-to-36-bit N, certifying factor extraction from L \ L_0 and testing
 *               classical dual-lattice (L*) estimators (log-phase + 4D separable DFT peaks).
 */
public final class SoftHomRegevProbe {

    private static final BigInteger ZERO        = BigInteger.ZERO;
    private static final BigInteger ONE         = BigInteger.ONE;
    private static final BigInteger TWO         = BigInteger.TWO;
    private static final BigInteger HUNDRED     = BigInteger.valueOf(100);
    private static final BigInteger NINETY_NINE = BigInteger.valueOf(99);
    private static final int[] FIRST_PRIMES     = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29};

    // -------------------------------------------------------------------------
    // 1. Primitive Number Theory: Jacobi Symbol, Continued Fractions, BSGS DLog
    // -------------------------------------------------------------------------
    public static int jacobiLong(long a, long n) {
        a %= n;
        if (a < 0) a += n;
        int result = 1;
        while (a != 0) {
            int tz = Long.numberOfTrailingZeros(a);
            a >>>= tz;
            if ((tz & 1) == 1) {
                long nMod8 = n & 7L;
                if (nMod8 == 3 || nMod8 == 5) result = -result;
            }
            long tmp = a; a = n; n = tmp;
            if ((a & 3L) == 3 && (n & 3L) == 3) result = -result;
            a %= n;
        }
        return (n == 1) ? result : 0;
    }

    /** Parity of the sum of the first 3 continued-fraction partial quotients of a / n. */
    private static int cfPartialQuotientParity(long a, long n) {
        long u = n, v = a;
        int parity = 0;
        for (int step = 0; step < 3 && v != 0; step++) {
            long q = u / v;
            parity ^= (int) (q & 1L);
            long rem = u - q * v;
            u = v;
            v = rem;
        }
        return parity;
    }

    private static long modPowLong(long base, long exp, long mod) {
        long res = 1L;
        long cur = base % mod;
        if (cur < 0) cur += mod;
        long e = exp;
        while (e > 0) {
            if ((e & 1L) == 1L) res = mulModLong(res, cur, mod);
            cur = mulModLong(cur, cur, mod);
            e >>>= 1;
        }
        return res;
    }

    private static long mulModLong(long a, long b, long mod) {
        return BigInteger.valueOf(a).multiply(BigInteger.valueOf(b)).mod(BigInteger.valueOf(mod)).longValue();
    }

    private static long findPrimitiveRoot(long p) {
        long phi = p - 1;
        long tmp = phi;
        long[] primeFactors = new long[32];
        int nf = 0;
        for (long d = 2; d * d <= tmp; d++) {
            if (tmp % d == 0) {
                primeFactors[nf++] = d;
                while (tmp % d == 0) tmp /= d;
            }
        }
        if (tmp > 1) primeFactors[nf++] = tmp;

        for (long g = 2; g < p; g++) {
            boolean ok = true;
            for (int i = 0; i < nf; i++) {
                if (modPowLong(g, phi / primeFactors[i], p) == 1L) {
                    ok = false;
                    break;
                }
            }
            if (ok) return g;
        }
        throw new IllegalStateException("No primitive root found for p=" + p);
    }

    /** Exact BSGS discrete log: returns e in [0, p-2] with g^e == target (mod p). */
    private static long bsgsDiscreteLog(long g, long target, long p) {
        long t = target % p;
        if (t < 0) t += p;
        int m = (int) Math.ceil(Math.sqrt((double) (p - 1)));
        Map<Long, Integer> baby = new HashMap<>(2 * m);
        long cur = 1L;
        for (int j = 0; j < m; j++) {
            baby.putIfAbsent(cur, j);
            cur = mulModLong(cur, g, p);
        }
        long gInvM = modPowLong(g, (p - 1) - (m % (p - 1)), p);
        long gamma = t;
        for (int i = 0; i <= m; i++) {
            Integer j = baby.get(gamma);
            if (j != null) {
                long e = (long) i * m + j;
                if (modPowLong(g, e, p) != t) throw new AssertionError("BSGS self-check failed");
                return e;
            }
            gamma = mulModLong(gamma, gInvM, p);
        }
        throw new IllegalStateException("BSGS failed to find discrete log");
    }

    // -------------------------------------------------------------------------
    // 2. Probe 1A & 1B: Soft-Homomorphism & HGJ Representation-Filter Audit
    // -------------------------------------------------------------------------
    private record MiStat(double miBits, double chiSqZ) {}

    private static MiStat computeMiAndZ(int[] feature, int kBins, int[] residue, int mBins) {
        int T = feature.length;
        int[][] counts = new int[kBins][mBins];
        int[] rowSum = new int[kBins];
        int[] colSum = new int[mBins];
        for (int i = 0; i < T; i++) {
            int f = feature[i];
            int r = residue[i];
            counts[f][r]++;
            rowSum[f]++;
            colSum[r]++;
        }

        double mi = 0.0;
        double chi2 = 0.0;
        int activeRows = 0;
        for (int k = 0; k < kBins; k++) if (rowSum[k] > 0) activeRows++;
        int df = Math.max(1, (activeRows - 1) * (mBins - 1));

        for (int k = 0; k < kBins; k++) {
            if (rowSum[k] == 0) continue;
            for (int r = 0; r < mBins; r++) {
                if (colSum[r] == 0) continue;
                double exp = (double) rowSum[k] * colSum[r] / T;
                int obs = counts[k][r];
                double diff = obs - exp;
                chi2 += (diff * diff) / exp;
                if (obs > 0) {
                    mi += ((double) obs / T) * (Math.log((double) T * obs / ((double) rowSum[k] * colSum[r])) / Math.log(2.0));
                }
            }
        }
        double z = (chi2 - df) / Math.sqrt(2.0 * df);
        return new MiStat(mi, z);
    }

    private static double pearsonZ(double[] x, double[] y) {
        int n = x.length;
        double mx = 0, my = 0;
        for (int i = 0; i < n; i++) { mx += x[i]; my += y[i]; }
        mx /= n; my /= n;
        double sxx = 0, syy = 0, sxy = 0;
        for (int i = 0; i < n; i++) {
            double dx = x[i] - mx, dy = y[i] - my;
            sxx += dx * dx; syy += dy * dy; sxy += dx * dy;
        }
        if (sxx == 0.0 || syy == 0.0) return 0.0;
        double r = sxy / Math.sqrt(sxx * syy);
        return r * Math.sqrt(n);
    }

    private static void runProbe1SoftHomomorphism() {
        System.out.println("=== PROBE 1A: Soft-Homomorphism Subgroup-Residue MI Upper-Bound Audit (single 62-bit N, T = 65,536; 30 tests = 6 observables x 5 moduli) ===");
        Random rng = new Random(20261216L);
        BigInteger[] npq = generateBalancedPair(62, rng);
        BigInteger N = npq[0], p = npq[1], q = npq[2];
        long nLong = N.longValueExact();

        // Pick a non-QR base (Jacobi = -1) for positive control, and QR base aQR = g^2 mod N
        long aCtrl = 2;
        while (jacobiLong(aCtrl, nLong) != -1) aCtrl++;
        long aQr = mulModLong(3L, 3L, nLong);
        while (BigInteger.valueOf(aQr).gcd(N).compareTo(ONE) != 0) aQr = mulModLong(aQr + 1, aQr + 1, nLong);

        int T = 65_536;
        int[] moduliM = {2, 3, 5, 7, 8};

        // Positive control check on Jacobi(aCtrl^s, N) vs s mod 2
        int[] ctrlFeat = new int[T];
        int[] sMod2 = new int[T];
        BigInteger cur = ONE;
        BigInteger aCtrlBig = BigInteger.valueOf(aCtrl);
        for (int s = 0; s < T; s++) {
            int j = jacobiLong(cur.longValueExact(), nLong);
            ctrlFeat[s] = (j == 1) ? 1 : 0;
            sMod2[s] = s & 1;
            cur = cur.multiply(aCtrlBig).mod(N);
        }
        MiStat ctrlStat = computeMiAndZ(ctrlFeat, 2, sMod2, 2);
        if (Math.abs(ctrlStat.miBits() - 1.0) > 1e-6) {
            throw new AssertionError("Positive control failed: expected MI=1.0 bit, got " + ctrlStat.miBits());
        }
        System.out.printf("  [CONTROL] Jacobi(a_nonQR^s, N) vs s mod 2: MI = %.6f bits, z = %+.1f [CALIBRATED]%n%n",
                ctrlStat.miBits(), ctrlStat.chiSqZ());

        // Extract 6 observables on QR orbit y_s = aQR^s mod N
        String[] featNames = {
                "Jacobi(y + 1, N)",
                "Jacobi(y - 1, N)",
                "LSB parity (y & 1)",
                "Top-3-bit bucket",
                "Popcount(y) mod 2",
                "CF-3 quotient parity"
        };
        int[] binCounts = {2, 2, 2, 8, 2, 2};
        int[][] feats = new int[featNames.length][T];

        cur = ONE;
        BigInteger aQrBig = BigInteger.valueOf(aQr);
        double nDbl = (double) nLong;
        for (int s = 0; s < T; s++) {
            long y = cur.longValueExact();
            int jp1 = jacobiLong(y + 1, nLong);
            int jm1 = jacobiLong(y - 1 + nLong, nLong);
            feats[0][s] = (jp1 >= 0) ? 1 : 0;
            feats[1][s] = (jm1 >= 0) ? 1 : 0;
            feats[2][s] = (int) (y & 1L);
            feats[3][s] = Math.min(7, (int) ((y / nDbl) * 8.0));
            feats[4][s] = Long.bitCount(y) & 1;
            feats[5][s] = cfPartialQuotientParity(y, nLong);
            cur = cur.multiply(aQrBig).mod(N);
        }

        System.out.println("  (Plug-in MI null bias = (K-1)(m-1)/(2*T*ln2): at m=8, 7.7e-5b for K=2, 5.4e-4b for K=8; Bonferroni 1% |z|~3.5)");
        System.out.println("  Projection (QR base)  |  m=2 z   |  m=3 z   |  m=5 z   |  m=7 z   |  m=8 z   | max MI (bits)");
        System.out.println("  ----------------------+----------+----------+----------+----------+----------+--------------");
        for (int fIdx = 0; fIdx < featNames.length; fIdx++) {
            double maxMi = 0.0;
            double[] zs = new double[moduliM.length];
            for (int mi = 0; mi < moduliM.length; mi++) {
                int m = moduliM[mi];
                int[] res = new int[T];
                for (int s = 0; s < T; s++) res[s] = s % m;
                MiStat st = computeMiAndZ(feats[fIdx], binCounts[fIdx], res, m);
                zs[mi] = st.chiSqZ();
                maxMi = Math.max(maxMi, st.miBits());
            }
            System.out.printf("  %-21s | %+7.2f  | %+7.2f  | %+7.2f  | %+7.2f  | %+7.2f  |   %.6f%n",
                    featNames[fIdx], zs[0], zs[1], zs[2], zs[3], zs[4], maxMi);
        }

        // Probe 1B: Direct HGJ representation-pair correlation y1 * y2 == a^{p+q} mod N
        System.out.println("\n=== PROBE 1B: Direct HGJ Pair-Correlation Upper-Bound Audit on y1 * y2 == a^{p+q} mod N (single 62-bit N, T = 65,536) ===");
        BigInteger target = aQrBig.modPow(N.add(ONE), N);
        BigInteger verifyTarget = aQrBig.modPow(p.add(q), N);
        if (!target.equals(verifyTarget)) throw new AssertionError("Fermat identity a^{N+1} != a^{p+q} mod N");

        double[][] x1 = new double[5][T];
        double[][] x2 = new double[5][T];
        String[] pairNames = {"Jacobi(y+1)", "LSB(y)", "y / N (real)", "Popcount(y)&1", "CF-3 parity"};

        BigInteger y1 = aQrBig;
        BigInteger aQrInv = aQrBig.modInverse(N);
        BigInteger y2 = target.multiply(aQrInv).mod(N);
        for (int i = 0; i < T; i++) {
            long v1 = y1.longValueExact();
            long v2 = y2.longValueExact();
            x1[0][i] = jacobiLong(v1 + 1, nLong);  x2[0][i] = jacobiLong(v2 + 1, nLong);
            x1[1][i] = v1 & 1L;                    x2[1][i] = v2 & 1L;
            x1[2][i] = v1 / nDbl;                  x2[2][i] = v2 / nDbl;
            x1[3][i] = Long.bitCount(v1) & 1;      x2[3][i] = Long.bitCount(v2) & 1;
            x1[4][i] = cfPartialQuotientParity(v1, nLong);
            x2[4][i] = cfPartialQuotientParity(v2, nLong);

            y1 = y1.multiply(aQrBig).mod(N);
            y2 = y2.multiply(aQrInv).mod(N);
        }
        for (int k = 0; k < pairNames.length; k++) {
            double z = pearsonZ(x1[k], x2[k]);
            System.out.printf("  Pair Corr %-14s: Pearson z = %+6.2f  (null |z| < 3.5)%n", pairNames[k], z);
        }
    }

    // -------------------------------------------------------------------------
    // 3. Exact Euclidean Modular Kernel & Integral LLL (for Regev Lattice L)
    // -------------------------------------------------------------------------
    /**
     * Exact Z-basis (d x d) of {z in Z^d : sum c[i]*z[i] == 0 (mod m)}.
     */
    private static BigInteger[][] modularKernelBasis(BigInteger[] c, BigInteger m) {
        int d = c.length;
        BigInteger[] cur = new BigInteger[d + 1];
        for (int i = 0; i < d; i++) cur[i] = c[i].mod(m);
        cur[d] = m;

        BigInteger[][] U = new BigInteger[d + 1][d + 1];
        for (int i = 0; i <= d; i++) {
            Arrays.fill(U[i], ZERO);
            U[i][i] = ONE;
        }

        while (true) {
            int pIdx = -1;
            int nonZero = 0;
            for (int i = 0; i <= d; i++) {
                if (cur[i].signum() != 0) {
                    nonZero++;
                    if (pIdx == -1 || cur[i].abs().compareTo(cur[pIdx].abs()) < 0) pIdx = i;
                }
            }
            if (nonZero <= 1) break;
            for (int i = 0; i <= d; i++) {
                if (i == pIdx || cur[i].signum() == 0) continue;
                BigInteger q = roundedDiv(cur[i], cur[pIdx]);
                if (q.signum() == 0) continue;
                cur[i] = cur[i].subtract(q.multiply(cur[pIdx]));
                for (int j = 0; j <= d; j++) {
                    U[i][j] = U[i][j].subtract(q.multiply(U[pIdx][j]));
                }
            }
        }

        BigInteger[][] basis = new BigInteger[d][d];
        int row = 0;
        for (int i = 0; i <= d; i++) {
            if (cur[i].signum() == 0) {
                System.arraycopy(U[i], 0, basis[row++], 0, d);
            }
        }
        if (row != d) throw new AssertionError("Kernel rank mismatch: got " + row);
        return basis;
    }

    private static BigInteger[][] matMul(BigInteger[][] A, BigInteger[][] B) {
        int n = A.length;
        BigInteger[][] C = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            Arrays.fill(C[i], ZERO);
            for (int k = 0; k < n; k++) {
                if (A[i][k].signum() == 0) continue;
                for (int j = 0; j < n; j++) {
                    C[i][j] = C[i][j].add(A[i][k].multiply(B[k][j]));
                }
            }
        }
        return C;
    }

    public static BigInteger[][] exactIntLLL(BigInteger[][] basisIn) {
        int n = basisIn.length;
        int m = basisIn[0].length;
        BigInteger[][] B = new BigInteger[n][m];
        for (int i = 0; i < n; i++) System.arraycopy(basisIn[i], 0, B[i], 0, m);

        BigInteger[] d = new BigInteger[n + 1];
        BigInteger[][] lam = new BigInteger[n + 1][n + 1];
        d[0] = ONE;

        for (int i = 1; i <= n; i++) {
            for (int j = 1; j <= i; j++) {
                BigInteger u = dot(B[i - 1], B[j - 1]);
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
            sizeReduce(B, d, lam, k, k - 1);
            BigInteger lambda = lam[k][k - 1];
            BigInteger lhs = HUNDRED.multiply(d[k].multiply(d[k - 2]).add(lambda.multiply(lambda)));
            BigInteger rhs = NINETY_NINE.multiply(d[k - 1].multiply(d[k - 1]));

            if (lhs.compareTo(rhs) < 0) {
                BigInteger[] tmp = B[k - 1]; B[k - 1] = B[k - 2]; B[k - 2] = tmp;
                for (int j = 1; j <= k - 2; j++) {
                    BigInteger t = lam[k][j]; lam[k][j] = lam[k - 1][j]; lam[k - 1][j] = t;
                }
                BigInteger bNew = divideExact(d[k - 2].multiply(d[k]).add(lambda.multiply(lambda)), d[k - 1]);
                for (int i = k + 1; i <= n; i++) {
                    BigInteger oldKm1 = lam[i][k - 1];
                    BigInteger oldK   = lam[i][k];
                    lam[i][k - 1] = divideExact(d[k - 2].multiply(oldK).add(lambda.multiply(oldKm1)), d[k - 1]);
                    lam[i][k]     = divideExact(d[k].multiply(oldKm1).subtract(lambda.multiply(oldK)), d[k - 1]);
                }
                d[k - 1] = bNew;
                k = Math.max(k - 1, 2);
            } else {
                for (int l = k - 2; l >= 1; l--) sizeReduce(B, d, lam, k, l);
                k++;
            }
        }
        if (!exactGramDet(B).equals(initDet)) throw new AssertionError("LLL recomputed Gram determinant broken");
        return B;
    }

    private static void sizeReduce(BigInteger[][] B, BigInteger[] d, BigInteger[][] lam, int k, int l) {
        if (lam[k][l].abs().shiftLeft(1).compareTo(d[l]) > 0) {
            BigInteger q = roundedDiv(lam[k][l], d[l]);
            for (int c = 0; c < B[0].length; c++) {
                B[k - 1][c] = B[k - 1][c].subtract(q.multiply(B[l - 1][c]));
            }
            lam[k][l] = lam[k][l].subtract(q.multiply(d[l]));
            for (int j = 1; j < l; j++) lam[k][j] = lam[k][j].subtract(q.multiply(lam[l][j]));
        }
    }

    // -------------------------------------------------------------------------
    // 4. Probe 2: Exact Regev Lattice L + Classical 4D Separable DFT Dual Audit
    // -------------------------------------------------------------------------
    private static BigInteger evalSignedProd(BigInteger[] bases, BigInteger[] z, BigInteger N) {
        BigInteger acc = ONE;
        for (int i = 0; i < bases.length; i++) {
            int sgn = z[i].signum();
            if (sgn == 0) continue;
            BigInteger b = (sgn > 0) ? bases[i] : bases[i].modInverse(N);
            acc = acc.multiply(b.modPow(z[i].abs(), N)).mod(N);
        }
        return acc;
    }

    private static double fracDistToInt(double x) {
        double f = x - Math.floor(x);
        return Math.min(f, 1.0 - f);
    }

    private static double dualAlignDist(double[] w, BigInteger[] z) {
        double dot = 0.0;
        for (int i = 0; i < w.length; i++) dot += w[i] * z[i].doubleValue();
        return fracDistToInt(dot);
    }

    /** Solves B * w = e_0 (first dual basis vector of L*) via partial-pivot Gaussian elimination. */
    private static double[] solveFirstDualVector(BigInteger[][] B) {
        int d = B.length;
        double[][] A = new double[d][d + 1];
        for (int i = 0; i < d; i++) {
            for (int j = 0; j < d; j++) A[i][j] = B[i][j].doubleValue();
            A[i][d] = (i == 0) ? 1.0 : 0.0;
        }
        for (int col = 0; col < d; col++) {
            int piv = col;
            for (int r = col + 1; r < d; r++) {
                if (Math.abs(A[r][col]) > Math.abs(A[piv][col])) piv = r;
            }
            double[] tmp = A[col]; A[col] = A[piv]; A[piv] = tmp;
            for (int r = col + 1; r < d; r++) {
                double f = A[r][col] / A[col][col];
                for (int c = col; c <= d; c++) A[r][c] -= f * A[col][c];
            }
        }
        double[] w = new double[d];
        for (int i = d - 1; i >= 0; i--) {
            double s = A[i][d];
            for (int j = i + 1; j < d; j++) s -= A[i][j] * w[j];
            w[i] = s / A[i][i];
        }
        return w;
    }

    /** Exact separable 4D DFT on an M^4 grid; returns top non-DC frequency vector k / M in [0, 1)^4. */
    private static double[] top4DDftFrequency(double[] realGrid, int M) {
        int total = M * M * M * M;
        double[] re = realGrid.clone();
        double[] im = new double[total];

        double[][] cosT = new double[M][M];
        double[][] sinT = new double[M][M];
        for (int k = 0; k < M; k++) {
            for (int x = 0; x < M; x++) {
                double ang = -2.0 * Math.PI * k * x / M;
                cosT[k][x] = Math.cos(ang);
                sinT[k][x] = Math.sin(ang);
            }
        }

        double[] tmpRe = new double[M];
        double[] tmpIm = new double[M];
        int[] strides = {M * M * M, M * M, M, 1};

        for (int dim = 0; dim < 4; dim++) {
            int stride = strides[dim];
            int block = stride * M;
            for (int base = 0; base < total; base += block) {
                for (int off = 0; off < stride; off++) {
                    for (int k = 0; k < M; k++) {
                        double sr = 0.0, si = 0.0;
                        for (int x = 0; x < M; x++) {
                            int idx = base + off + x * stride;
                            double r = re[idx], ii = im[idx];
                            double c = cosT[k][x], s = sinT[k][x];
                            sr += r * c - ii * s;
                            si += r * s + ii * c;
                        }
                        tmpRe[k] = sr;
                        tmpIm[k] = si;
                    }
                    for (int k = 0; k < M; k++) {
                        int idx = base + off + k * stride;
                        re[idx] = tmpRe[k];
                        im[idx] = tmpIm[k];
                    }
                }
            }
        }

        double bestMagSq = -1.0;
        int bestIdx = 1;
        for (int idx = 1; idx < total; idx++) {
            double magSq = re[idx] * re[idx] + im[idx] * im[idx];
            if (magSq > bestMagSq) {
                bestMagSq = magSq;
                bestIdx = idx;
            }
        }
        int k3 = bestIdx % M;
        int k2 = (bestIdx / M) % M;
        int k1 = (bestIdx / (M * M)) % M;
        int k0 = bestIdx / (M * M * M);
        return new double[]{(double) k0 / M, (double) k1 / M, (double) k2 / M, (double) k3 / M};
    }

    private static void runProbe2RegevLattice() {
        System.out.println("\n=== PROBE 2: Regev Lattice L (d = 4 << sqrt(log N)) & Classical Dual-Oracle (L*) Audit ===");
        System.out.println("  Metric: fractional distance dist(<w, z*>, Z) in [0, 0.5]; uniform random mean = 0.2500.\n");

        Random rng = new Random(20261217L);
        int d = 4;
        int M = 8; // 8^4 = 4,096 grid points
        int[] bitSizes = {28, 32, 36};
        int trialsPerSize = 20;

        System.out.println("  Bits | Factored | Avg ||z*||2 | BoxColl | QuantumCtrl | LogPhase w | 4D-DFT Cos | 4D-DFT Jac");
        System.out.println("  -----+----------+-------------+---------+-------------+------------+------------+-----------");

        for (int bits : bitSizes) {
            int factored = 0, boxCollisions = 0;
            double sumNorm = 0, sumQCtrl = 0, sumLogW = 0, sumDftCos = 0, sumDftJac = 0;

            for (int tr = 0; tr < trialsPerSize; tr++) {
                BigInteger[] npq = generateBalancedPair(bits, rng);
                BigInteger N = npq[0], p = npq[1], q = npq[2];
                long pLong = p.longValueExact(), qLong = q.longValueExact(), nLong = N.longValueExact();

                BigInteger[] bBases = new BigInteger[d];
                BigInteger[] aBases = new BigInteger[d];
                for (int i = 0; i < d; i++) {
                    bBases[i] = BigInteger.valueOf(FIRST_PRIMES[i]);
                    aBases[i] = bBases[i].multiply(bBases[i]).mod(N);
                }

                // Step 1: Exact BSGS discrete logs mod p and mod q
                long gp = findPrimitiveRoot(pLong);
                long gq = findPrimitiveRoot(qLong);
                BigInteger[] ep = new BigInteger[d];
                BigInteger[] eq = new BigInteger[d];
                for (int i = 0; i < d; i++) {
                    ep[i] = BigInteger.valueOf(bsgsDiscreteLog(gp, FIRST_PRIMES[i], pLong));
                    eq[i] = BigInteger.valueOf(bsgsDiscreteLog(gq, FIRST_PRIMES[i], qLong));
                }

                // Step 2: Exact Z-basis of L = {z : sum ep*z == 0 mod (p-1)/2, sum eq*z == 0 mod (q-1)/2}
                BigInteger mp = p.subtract(ONE).shiftRight(1);
                BigInteger mq = q.subtract(ONE).shiftRight(1);
                BigInteger[][] B1 = modularKernelBasis(ep, mp);
                BigInteger[] eqProj = new BigInteger[d];
                for (int r = 0; r < d; r++) eqProj[r] = dot(B1[r], eq).mod(mq);
                BigInteger[][] Y2 = modularKernelBasis(eqProj, mq);
                BigInteger[][] BL = exactIntLLL(matMul(Y2, B1));

                // Certify every reduced basis vector lies in L and extract shortest factoring z* in L \ L_0
                BigInteger[] zStar = null;
                int zStarIdx = -1;
                for (int r = 0; r < d; r++) {
                    if (!evalSignedProd(aBases, BL[r], N).equals(ONE)) {
                        throw new AssertionError("Lattice basis vector not in Regev lattice L!");
                    }
                    BigInteger x = evalSignedProd(bBases, BL[r], N);
                    if (!x.multiply(x).mod(N).equals(ONE)) {
                        throw new AssertionError("Expected x^2 == 1 mod N");
                    }
                    if (zStar == null && !x.equals(ONE) && !x.equals(N.subtract(ONE))) {
                        BigInteger g = x.subtract(ONE).gcd(N);
                        if (g.equals(p) || g.equals(q)) {
                            zStar = BL[r];
                            zStarIdx = r;
                        }
                    }
                }
                if (zStar == null) {
                    // Fallback: check pairwise sums/differences of shortest LLL vectors
                    outer:
                    for (int i = 0; i < d; i++) {
                        for (int j = i + 1; j < d; j++) {
                            for (int sgn : new int[]{1, -1}) {
                                BigInteger[] comb = new BigInteger[d];
                                for (int c = 0; c < d; c++) {
                                    comb[c] = (sgn == 1) ? BL[i][c].add(BL[j][c]) : BL[i][c].subtract(BL[j][c]);
                                }
                                BigInteger x = evalSignedProd(bBases, comb, N);
                                if (!x.equals(ONE) && !x.equals(N.subtract(ONE))) {
                                    zStar = comb;
                                    break outer;
                                }
                            }
                        }
                    }
                }
                if (zStar != null) factored++;
                else zStar = BL[0];

                double norm2 = Math.sqrt(dot(zStar, zStar).doubleValue());
                sumNorm += norm2;

                // Calibrated quantum-idealized control: true dual vector + small Gaussian noise
                double[] wTrue = solveFirstDualVector(BL);
                if (zStarIdx != 0) {
                    // Any true dual vector in L* satisfies <wTrue, z> in Z for ALL z in L!
                    if (dualAlignDist(wTrue, zStar) > 1e-6) {
                        throw new AssertionError("Exact dual vector failed <w, z*> in Z check");
                    }
                }
                double[] wNoisy = new double[d];
                double sigma = 0.03 / Math.max(1.0, norm2);
                for (int i = 0; i < d; i++) wNoisy[i] = wTrue[i] + rng.nextGaussian() * sigma;
                sumQCtrl += dualAlignDist(wNoisy, zStar);

                // Classical Estimator A: Log-space phase w_i = ln(a_i) / ln(N) mod 1
                double[] wLog = new double[d];
                double lnN = Math.log((double) nLong);
                for (int i = 0; i < d; i++) {
                    wLog[i] = (Math.log(aBases[i].doubleValue()) / lnN) % 1.0;
                }
                sumLogW += dualAlignDist(wLog, zStar);

                // Classical Estimators B & C: Separable 4D DFT of cos(2pi*y/N) and Jacobi(y+1, N) on [0, M)^4
                long[][] aPows = new long[d][M];
                for (int i = 0; i < d; i++) {
                    aPows[i][0] = 1L;
                    long ai = aBases[i].longValueExact();
                    for (int e = 1; e < M; e++) aPows[i][e] = mulModLong(aPows[i][e - 1], ai, nLong);
                }

                double[] gridCos = new double[M * M * M * M];
                double[] gridJac = new double[M * M * M * M];
                double twoPiOverN = 2.0 * Math.PI / (double) nLong;
                int idx = 0;
                for (int z0 = 0; z0 < M; z0++) {
                    long p0 = aPows[0][z0];
                    for (int z1 = 0; z1 < M; z1++) {
                        long p1 = mulModLong(p0, aPows[1][z1], nLong);
                        for (int z2 = 0; z2 < M; z2++) {
                            long p2 = mulModLong(p1, aPows[2][z2], nLong);
                            for (int z3 = 0; z3 < M; z3++) {
                                long y = mulModLong(p2, aPows[3][z3], nLong);
                                if (y == 1L && idx > 0) boxCollisions++;
                                gridCos[idx] = Math.cos(twoPiOverN * y);
                                gridJac[idx] = jacobiLong(y + 1, nLong);
                                idx++;
                            }
                        }
                    }
                }

                double[] wCos = top4DDftFrequency(gridCos, M);
                double[] wJac = top4DDftFrequency(gridJac, M);
                sumDftCos += dualAlignDist(wCos, zStar);
                sumDftJac += dualAlignDist(wJac, zStar);
            }

            System.out.printf("   %2d  |  %2d / %2d |    %7.2f  |   %4d  |    %.4f   |   %.4f   |   %.4f   |   %.4f%n",
                    bits, factored, trialsPerSize, sumNorm / trialsPerSize, boxCollisions,
                    sumQCtrl / trialsPerSize, sumLogW / trialsPerSize,
                    sumDftCos / trialsPerSize, sumDftJac / trialsPerSize);
        }
    }

    // -------------------------------------------------------------------------
    // 5. Utilities & Startup Self-Tests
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

    private static BigInteger dot(BigInteger[] a, BigInteger[] b) {
        BigInteger acc = ZERO;
        for (int i = 0; i < a.length; i++) {
            if (a[i].signum() != 0 && b[i].signum() != 0) acc = acc.add(a[i].multiply(b[i]));
        }
        return acc;
    }

    private static BigInteger roundedDiv(BigInteger num, BigInteger den) {
        if (den.signum() < 0) { num = num.negate(); den = den.negate(); }
        BigInteger half = den.shiftRight(1);
        return (num.signum() >= 0) ? num.add(half).divide(den) : num.subtract(half).divide(den);
    }

    private static BigInteger divideExact(BigInteger num, BigInteger den) {
        BigInteger[] qr = num.divideAndRemainder(den);
        if (qr[1].signum() != 0) throw new AssertionError("Exact division failed");
        return qr[0];
    }

    private static void verifyJacobi() {
        long[] primes = {5, 7, 11, 13, 17, 19, 23, 29, 97, 101};
        for (long p : primes) {
            for (long a = 0; a < p; a++) {
                int j = jacobiLong(a, p);
                long e = (a == 0) ? 0 : modPowLong(a, (p - 1) / 2, p);
                int exp = (e == 0) ? 0 : (e == 1 ? 1 : -1);
                if (j != exp) throw new AssertionError("Jacobi mismatch at a=" + a + ", p=" + p);
            }
        }
        System.out.println("Primitive Jacobi symbol verified against Euler criterion [PASS]\n");
    }

    public static void main(String[] args) {
        verifyJacobi();
        runProbe1SoftHomomorphism();
        runProbe2RegevLattice();
    }

    // Recomputed exact Gram determinant & pivoted Bareiss determinant (non-vacuous LLL verification)
    private static BigInteger exactGramDet(BigInteger[][] B) {
        int n = B.length;
        BigInteger[][] G = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            for (int j = i; j < n; j++) {
                BigInteger v = dot(B[i], B[j]);
                G[i][j] = v;
                G[j][i] = v;
            }
        }
        return exactSquareDet(G);
    }

    private static BigInteger exactSquareDet(BigInteger[][] M) {
        int n = M.length;
        BigInteger[][] a = new BigInteger[n][n];
        for (int i = 0; i < n; i++) System.arraycopy(M[i], 0, a[i], 0, n);
        BigInteger prevPivot = BigInteger.ONE;
        int sign = 1;
        for (int k = 0; k < n - 1; k++) {
            int piv = k;
            while (piv < n && a[piv][k].signum() == 0) piv++;
            if (piv == n) return BigInteger.ZERO;
            if (piv != k) {
                BigInteger[] tmp = a[k]; a[k] = a[piv]; a[piv] = tmp;
                sign = -sign;
            }
            BigInteger akk = a[k][k];
            for (int i = k + 1; i < n; i++) {
                for (int j = k + 1; j < n; j++) {
                    BigInteger num = a[i][j].multiply(akk).subtract(a[i][k].multiply(a[k][j]));
                    a[i][j] = divideExact(num, prevPivot);
                }
            }
            prevPivot = akk;
        }
        BigInteger det = a[n - 1][n - 1];
        return (sign < 0) ? det.negate() : det;
    }
}
