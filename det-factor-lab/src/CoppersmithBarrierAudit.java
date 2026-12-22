import java.math.BigInteger;
import java.util.Arrays;
import java.util.stream.IntStream;
import java.util.Random;

/**
 * CoppersmithBarrierAudit (JDK 21+, tested on JDK 27)
 *
 * Days 1-2 empirical falsification of Walls 1 and 2 on the deterministic
 * O~(N^{1/5}) -> O~(N^{1/6}) factoring frontier using exact integral LLL
 * (de Weger 1987 / Cohen Alg. 2.6.7):
 *   - Self-test: Exact integral LLL Gram-determinant, Lovasz, and unimodularity check.
 *   - Test 1 (Wall 1): Laurent Taylor lattice exponent floor gamma(u, v) on 128-bit N.
 *   - Test 2 (Wall 2): Coron (2004) bivariate Coppersmith lattice + exact Res_y(f, h)
 *                      independence audit across beta in [1/6, 0.35] on 96-bit N.
 */
public final class CoppersmithBarrierAudit {

    private static final BigInteger ZERO = BigInteger.ZERO;
    private static final BigInteger ONE  = BigInteger.ONE;
    private static final BigInteger HUNDRED = BigInteger.valueOf(100);
    private static final BigInteger NINETY_NINE = BigInteger.valueOf(99);

    // -------------------------------------------------------------------------
    // 1. Exact Integral LLL (de Weger / Cohen Alg. 2.6.7, delta = 99/100)
    // -------------------------------------------------------------------------
    public record LllResult(BigInteger[][] B, BigInteger[][] U, BigInteger gramDet) {}

    public static LllResult exactIntLLL(BigInteger[][] basisIn) {
        int n = basisIn.length;
        int m = basisIn[0].length;
        BigInteger[][] B = new BigInteger[n][m];
        BigInteger[][] U = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            System.arraycopy(basisIn[i], 0, B[i], 0, m);
            Arrays.fill(U[i], ZERO);
            U[i][i] = ONE;
        }

        // 1-indexed Gram determinants d[0..n] and exact numerators lam[1..n][1..n]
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
        BigInteger initialDet = d[n];

        int k = 2;
        while (k <= n) {
            sizeReduce(B, U, d, lam, k, k - 1);

            // Lovasz condition: 100 * (d[k]*d[k-2] + lam[k][k-1]^2) >= 99 * d[k-1]^2
            BigInteger lambda = lam[k][k - 1];
            BigInteger lhs = HUNDRED.multiply(d[k].multiply(d[k - 2]).add(lambda.multiply(lambda)));
            BigInteger rhs = NINETY_NINE.multiply(d[k - 1].multiply(d[k - 1]));

            if (lhs.compareTo(rhs) < 0) {
                BigInteger[] tmpB = B[k - 1]; B[k - 1] = B[k - 2]; B[k - 2] = tmpB;
                BigInteger[] tmpU = U[k - 1]; U[k - 1] = U[k - 2]; U[k - 2] = tmpU;
                for (int j = 1; j <= k - 2; j++) {
                    BigInteger t = lam[k][j]; lam[k][j] = lam[k - 1][j]; lam[k - 1][j] = t;
                }
                BigInteger bNew = divideExact(d[k - 2].multiply(d[k]).add(lambda.multiply(lambda)), d[k - 1]);
                for (int i = k + 1; i <= n; i++) {
                    BigInteger oldKm1 = lam[i][k - 1];
                    BigInteger oldK   = lam[i][k];
                    lam[i][k - 1] = divideExact(
                            d[k - 2].multiply(oldK).add(lambda.multiply(oldKm1)), d[k - 1]);
                    lam[i][k] = divideExact(
                            d[k].multiply(oldKm1).subtract(lambda.multiply(oldK)), d[k - 1]);
                }
                d[k - 1] = bNew;
                k = Math.max(k - 1, 2);
            } else {
                for (int l = k - 2; l >= 1; l--) {
                    sizeReduce(B, U, d, lam, k, l);
                }
                k++;
            }
        }

        if (!exactGramDet(B).equals(initialDet)) {
            throw new AssertionError("LLL recomputed Gram determinant invariant broken");
        }
        if (!exactSquareDet(U).abs().equals(BigInteger.ONE)) {
            throw new AssertionError("LLL unimodularity |det(U)| != 1");
        }
        for (int i = 0; i < n; i++) {
            for (int c = 0; c < m; c++) {
                BigInteger acc = ZERO;
                for (int r = 0; r < n; r++) {
                    if (U[i][r].signum() != 0 && basisIn[r][c].signum() != 0) {
                        acc = acc.add(U[i][r].multiply(basisIn[r][c]));
                    }
                }
                if (!acc.equals(B[i][c])) {
                    throw new AssertionError("LLL U * B_in != B_out");
                }
            }
        }
        // Non-decreasing exact-Euclidean-norm row sorting (unimodular row permutation)
        Integer[] ord = new Integer[n];
        BigInteger[] rowNorms = new BigInteger[n];
        for (int i = 0; i < n; i++) { ord[i] = i; rowNorms[i] = dot(B[i], B[i]); }
        Arrays.sort(ord, java.util.Comparator.comparing(i -> rowNorms[i]));
        BigInteger[][] sB = new BigInteger[n][];
        BigInteger[][] sU = new BigInteger[n][];
        for (int i = 0; i < n; i++) { sB[i] = B[ord[i]]; sU[i] = U[ord[i]]; }
        return new LllResult(sB, sU, d[n]);
    }

    private static void sizeReduce(
            BigInteger[][] B, BigInteger[][] U, BigInteger[] d, BigInteger[][] lam, int k, int l) {
        if (lam[k][l].abs().shiftLeft(1).compareTo(d[l]) > 0) {
            BigInteger q = roundedDiv(lam[k][l], d[l]);
            int m = B[0].length;
            int n = B.length;
            for (int c = 0; c < m; c++) {
                B[k - 1][c] = B[k - 1][c].subtract(q.multiply(B[l - 1][c]));
            }
            for (int c = 0; c < n; c++) {
                U[k - 1][c] = U[k - 1][c].subtract(q.multiply(U[l - 1][c]));
            }
            lam[k][l] = lam[k][l].subtract(q.multiply(d[l]));
            for (int j = 1; j < l; j++) {
                lam[k][j] = lam[k][j].subtract(q.multiply(lam[l][j]));
            }
        }
    }

    // -------------------------------------------------------------------------
    // 2. Test 1 (Wall 1): Laurent Taylor Lattice Exponent Floor
    // -------------------------------------------------------------------------
    private static BigInteger[] generateBalancedPair(int totalBits, long seed) {
        Random rng = new Random(seed);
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

    private static BigInteger binom(int n, int k) {
        if (k < 0 || k > n) return ZERO;
        BigInteger res = ONE;
        for (int i = 1; i <= k; i++) {
            res = res.multiply(BigInteger.valueOf(n - i + 1)).divide(BigInteger.valueOf(i));
        }
        return res;
    }

    /**
     * Builds the D x D Taylor lattice for F(x) = sum_{j=1}^u c_{-j}(N/x)^j + sum_{j=1}^v c_j x^j
     * around p0 = p - Delta, extracts the shortest LLL vector c, verifies Fermat congruence
     * mod (p - 1), and returns exact K_max = max_{t in {+Delta, -Delta, +Delta/2}} |g(p0+t) - g(p0)|.
     */
    private static BigInteger evalLaurentLatticeError(
            BigInteger N, BigInteger p, BigInteger q, int u, int v, BigInteger deltaInt) {
        int D = u + v;
        BigInteger p0 = p.subtract(deltaInt);
        if (p0.signum() <= 0) throw new IllegalArgumentException("Delta too large");

        // Scale all Taylor entries by 2^P so even the D-th column has >= 64 bits of integer precision
        int shiftDelta = Math.max(1, p0.bitLength() - deltaInt.bitLength());
        int P = Math.max(64, D * shiftDelta + 64);

        BigInteger[][] A = new BigInteger[D][D];
        // Rows 0 .. u-1: phi_{-j}(x) = (N/x)^j, j = 1..u
        for (int j = 1; j <= u; j++) {
            BigInteger nPow = N.pow(j);
            for (int k = 1; k <= D; k++) {
                BigInteger coef = binom(j + k - 1, k);
                if ((k & 1) == 1) coef = coef.negate();
                BigInteger num = coef.multiply(nPow).multiply(deltaInt.pow(k)).shiftLeft(P);
                BigInteger den = p0.pow(j + k);
                A[j - 1][k - 1] = roundedDiv(num, den);
            }
        }
        // Rows u .. u+v-1: phi_{+j}(x) = x^j, j = 1..v
        for (int j = 1; j <= v; j++) {
            for (int k = 1; k <= D; k++) {
                if (k > j) {
                    A[u + j - 1][k - 1] = ZERO;
                } else {
                    BigInteger coef = binom(j, k);
                    A[u + j - 1][k - 1] = coef.multiply(p0.pow(j - k)).multiply(deltaInt.pow(k)).shiftLeft(P);
                }
            }
        }

        LllResult lll = exactIntLLL(A);
        BigInteger[] c = lll.U()[0]; // shortest vector's exact integer coefficients

        // Certify exact Fermat congruence: g(p) == sum c_{-j} N^j + sum c_j (mod p - 1)
        BigInteger gp = ZERO;
        BigInteger fermatTarget = ZERO;
        for (int j = 1; j <= u; j++) {
            gp = gp.add(c[j - 1].multiply(q.pow(j)));
            fermatTarget = fermatTarget.add(c[j - 1].multiply(N.pow(j)));
        }
        for (int j = 1; j <= v; j++) {
            gp = gp.add(c[u + j - 1].multiply(p.pow(j)));
            fermatTarget = fermatTarget.add(c[u + j - 1]);
        }
        if (!gp.subtract(fermatTarget).mod(p.subtract(ONE)).equals(ZERO)) {
            throw new AssertionError("Fermat congruence mod (p-1) violated!");
        }

        // Exact rational |g(p0 + t) - g(p0)| at t in {+Delta, -Delta, +Delta/2}
        BigInteger[] probeX = {p, p0.subtract(deltaInt), p0.add(deltaInt.shiftRight(1))};
        BigInteger maxK = ZERO;
        for (BigInteger x : probeX) {
            BigInteger err = exactCeilAbsLaurentDiff(N, p0, x, u, v, c);
            if (err.compareTo(maxK) > 0) maxK = err;
        }
        return maxK;
    }

    /** Exact ceil(|g(x) - g(p0)|) over common denominator x^u * p0^u. */
    private static BigInteger exactCeilAbsLaurentDiff(
            BigInteger N, BigInteger p0, BigInteger x, int u, int v, BigInteger[] c) {
        BigInteger xU = x.pow(u);
        BigInteger p0U = p0.pow(u);
        BigInteger den = xU.multiply(p0U);
        BigInteger num = ZERO;

        for (int j = 1; j <= u; j++) {
            if (c[j - 1].signum() == 0) continue;
            // (N/x)^j - (N/p0)^j = N^j * (p0^j - x^j) / (x^j * p0^j)
            BigInteger term = c[j - 1].multiply(N.pow(j))
                    .multiply(p0.pow(j).subtract(x.pow(j)))
                    .multiply(x.pow(u - j))
                    .multiply(p0.pow(u - j));
            num = num.add(term);
        }
        for (int j = 1; j <= v; j++) {
            if (c[u + j - 1].signum() == 0) continue;
            BigInteger term = c[u + j - 1].multiply(x.pow(j).subtract(p0.pow(j))).multiply(den);
            num = num.add(term);
        }
        BigInteger absNum = num.abs();
        BigInteger[] qr = absNum.divideAndRemainder(den);
        return (qr[1].signum() == 0) ? qr[0] : qr[0].add(ONE);
    }

    private static void runWall1Audit() {
        System.out.println("=== TEST 1 (WALL 1, Oracle-Aided, bracket [0.12, 0.32], 3-pt probe): Laurent Taylor Lattice Exponent Floor (128-bit N) ===");
        BigInteger[] npq = generateBalancedPair(128, 20261216L);
        BigInteger N = npq[0], p = npq[1], q = npq[2];
        double lnN = logBig(N);

        int[][] shapes = {{1, 0}, {1, 1}, {2, 1}, {2, 2}, {3, 2}, {3, 3}};
        System.out.println("  Shape (u,v) | Dim D | Theory gamma | Empirical gamma | log_N(K) | log_N(1/delta) | Fermat");
        System.out.println("  ------------+-------+--------------+-----------------+----------+----------------+-------");

        for (int[] sh : shapes) {
            int u = sh[0], v = sh[1], D = u + v;
            double theoryGamma = (double) (u * (u + 1) + v * (v + 1)) / (2.0 * D * (D + 3));

            // Binary search gamma in [0.12, 0.32] for balance log_N(K) == gamma (i.e. K == delta^-1)
            double lo = 0.12, hi = 0.32;
            BigInteger bestK = ONE;
            double bestGamma = 0.25;
            double bestLogInvDelta = 0.25;

            for (int iter = 0; iter < 28; iter++) {
                double mid = 0.5 * (lo + hi);
                BigInteger deltaInt = bigPowFraction(p, 1.0 - 2.0 * mid); // Delta = p * N^-mid ~ p^(1 - 2*mid)
                if (deltaInt.compareTo(BigInteger.valueOf(8)) < 0) deltaInt = BigInteger.valueOf(8);
                BigInteger K = evalLaurentLatticeError(N, p, q, u, v, deltaInt);
                double logK = logBig(K.max(ONE)) / lnN;
                double logInvDelta = (logBig(p) - logBig(deltaInt)) / lnN;

                bestK = K;
                bestGamma = Math.max(logK, logInvDelta);
                bestLogInvDelta = logInvDelta;

                // Larger mid -> smaller delta -> smaller K, larger 1/delta
                if (logK > logInvDelta) lo = mid;
                else hi = mid;
            }
            double finalLogK = logBig(bestK.max(ONE)) / lnN;
            System.out.printf("     (%d, %d)   |   %d   |    %.4f    |     %.4f      |  %.4f  |     %.4f     | [PASS]%n",
                    u, v, D, theoryGamma, bestGamma, finalLogK, bestLogInvDelta);
        }
    }

    // -------------------------------------------------------------------------
    // 3. Test 2 (Wall 2): Coron (2004) Bivariate Coppersmith + Exact Res_y(f, h)
    // -------------------------------------------------------------------------
    private static BigInteger[] uniPolyAdd(BigInteger[] a, BigInteger[] b) {
        int len = Math.max(a.length, b.length);
        BigInteger[] out = new BigInteger[len];
        for (int i = 0; i < len; i++) {
            BigInteger av = (i < a.length) ? a[i] : ZERO;
            BigInteger bv = (i < b.length) ? b[i] : ZERO;
            out[i] = av.add(bv);
        }
        return trimUni(out);
    }

    private static BigInteger[] uniPolyMul(BigInteger[] a, BigInteger[] b) {
        if ((a.length == 1 && a[0].signum() == 0) || (b.length == 1 && b[0].signum() == 0)) {
            return new BigInteger[]{ZERO};
        }
        BigInteger[] out = new BigInteger[a.length + b.length - 1];
        Arrays.fill(out, ZERO);
        for (int i = 0; i < a.length; i++) {
            if (a[i].signum() == 0) continue;
            for (int j = 0; j < b.length; j++) {
                if (b[j].signum() == 0) continue;
                out[i + j] = out[i + j].add(a[i].multiply(b[j]));
            }
        }
        return trimUni(out);
    }

    private static BigInteger[] uniPolyPow(BigInteger[] base, int exp) {
        BigInteger[] res = {ONE};
        for (int i = 0; i < exp; i++) res = uniPolyMul(res, base);
        return res;
    }

    private static BigInteger[] trimUni(BigInteger[] a) {
        int d = a.length - 1;
        while (d > 0 && a[d].signum() == 0) d--;
        return (d == a.length - 1) ? a : Arrays.copyOf(a, d + 1);
    }

    private static BigInteger evalUni(BigInteger[] poly, BigInteger x) {
        BigInteger acc = ZERO;
        for (int i = poly.length - 1; i >= 0; i--) acc = acc.multiply(x).add(poly[i]);
        return acc;
    }

    private static BigInteger evalBivar(BigInteger[][] h, BigInteger x, BigInteger y) {
        int k = h.length - 1;
        BigInteger[] xP = new BigInteger[k + 1];
        BigInteger[] yP = new BigInteger[k + 1];
        xP[0] = ONE; yP[0] = ONE;
        for (int i = 1; i <= k; i++) {
            xP[i] = xP[i - 1].multiply(x);
            yP[i] = yP[i - 1].multiply(y);
        }
        BigInteger sum = ZERO;
        for (int a = 0; a <= k; a++) {
            for (int b = 0; b <= k; b++) {
                if (h[a][b].signum() != 0) sum = sum.add(h[a][b].multiply(xP[a]).multiply(yP[b]));
            }
        }
        return sum;
    }

    /**
     * Exact resultant Res_y(A(x)y + C(x), h(x, y)) = sum_{b=0}^{dy} h_b(x) (-C(x))^b A(x)^{dy-b}.
     * Returns {0} iff f(x, y) divides h(x, y) over Q[x, y] (algebraic dependence).
     */
    private static BigInteger[] exactResultantLinearY(
            BigInteger B, BigInteger x0, BigInteger y0, BigInteger c0, BigInteger[][] h) {
        int k = h.length - 1;
        int dy = -1;
        for (int b = k; b >= 0; b--) {
            for (int a = 0; a <= k; a++) {
                if (h[a][b].signum() != 0) { dy = b; break; }
            }
            if (dy >= 0) break;
        }
        if (dy < 0) return new BigInteger[]{ZERO};

        BigInteger[] Ax = {x0, B};                  // B*x + x0
        BigInteger[] negCx = {c0.negate(), y0.negate()}; // -(y0*x + c0)
        BigInteger[] res = {ZERO};

        for (int b = 0; b <= dy; b++) {
            BigInteger[] hb = new BigInteger[k + 1];
            for (int a = 0; a <= k; a++) hb[a] = h[a][b];
            hb = trimUni(hb);
            if (hb.length == 1 && hb[0].signum() == 0) continue;
            BigInteger[] term = uniPolyMul(hb, uniPolyMul(uniPolyPow(negCx, b), uniPolyPow(Ax, dy - b)));
            res = uniPolyAdd(res, term);
        }
        return trimUni(res);
    }

    private static void runCoronBivariateCheck(
            BigInteger N, BigInteger p, BigInteger q, int k, double beta) {
        BigInteger B = bigPowFraction(N, beta);
        if (!B.testBit(0)) B = B.add(ONE);
        while (!B.gcd(N).equals(ONE)) B = B.add(BigInteger.TWO);

        BigInteger[] px = p.divideAndRemainder(B);
        BigInteger[] qy = q.divideAndRemainder(B);
        BigInteger xStar = px[0], x0 = px[1];
        BigInteger yStar = qy[0], y0 = qy[1];
        BigInteger c0 = divideExact(x0.multiply(y0).subtract(N), B);

        // Tight upper bounds X, Y > x*, y*
        BigInteger X = N.sqrt().shiftLeft(1).divide(B).add(ONE);
        BigInteger Y = X;
        if (xStar.compareTo(X) >= 0 || yStar.compareTo(Y) >= 0) {
            X = xStar.max(yStar).multiply(BigInteger.TWO).add(ONE);
            Y = X;
        }

        BigInteger W = B.multiply(X).multiply(Y)
                .max(y0.multiply(X))
                .max(x0.multiply(Y))
                .max(c0.abs());

        // Theoretical Coron quotient ratio: ((XY)^((3k+1)/2) / W^k)^(1/(2k+1))
        double logXY = logBig(X) + logBig(Y);
        double logW = logBig(W);
        double theoryLogRatio = (0.5 * (3 * k + 1) * logXY - k * logW) / (2.0 * k + 1.0);

        // Choose prime modulus n > 16 * k^2 * W * (XY)^{k-1} coprime to c0
        BigInteger n = BigInteger.valueOf(16L * k * k)
                .multiply(W)
                .multiply(X.multiply(Y).pow(k - 1))
                .nextProbablePrime();
        while (c0.mod(n).signum() == 0) n = n.nextProbablePrime();

        BigInteger c0Inv = c0.mod(n).modInverse(n);
        BigInteger f0_10 = y0.multiply(c0Inv).mod(n);
        BigInteger f0_01 = x0.multiply(c0Inv).mod(n);
        BigInteger f0_11 = B.multiply(c0Inv).mod(n);

        // Build (k+1)^2 x (k+1)^2 Coron lattice
        int dim = (k + 1) * (k + 1);
        BigInteger[] xPow = new BigInteger[k + 1];
        BigInteger[] yPow = new BigInteger[k + 1];
        xPow[0] = ONE; yPow[0] = ONE;
        for (int i = 1; i <= k; i++) {
            xPow[i] = xPow[i - 1].multiply(X);
            yPow[i] = yPow[i - 1].multiply(Y);
        }

        BigInteger[][] basis = new BigInteger[dim][dim];
        for (BigInteger[] row : basis) Arrays.fill(row, ZERO);

        int rowIdx = 0;
        // k^2 shifts x^i y^j f0(x, y) for 0 <= i, j <= k-1
        for (int i = 0; i < k; i++) {
            for (int j = 0; j < k; j++) {
                basis[rowIdx][i * (k + 1) + j] = xPow[i].multiply(yPow[j]);
                basis[rowIdx][(i + 1) * (k + 1) + j] = f0_10.multiply(xPow[i + 1]).multiply(yPow[j]);
                basis[rowIdx][i * (k + 1) + (j + 1)] = f0_01.multiply(xPow[i]).multiply(yPow[j + 1]);
                basis[rowIdx][(i + 1) * (k + 1) + (j + 1)] = f0_11.multiply(xPow[i + 1]).multiply(yPow[j + 1]);
                rowIdx++;
            }
        }
        // 2k + 1 boundary shifts n * x^a y^b (a == k or b == k)
        for (int a = 0; a <= k; a++) {
            for (int b = 0; b <= k; b++) {
                if (a < k && b < k) continue;
                basis[rowIdx++][a * (k + 1) + b] = n.multiply(xPow[a]).multiply(yPow[b]);
            }
        }

        long t0 = System.nanoTime();
        LllResult lll = exactIntLLL(basis);
        long ms = (System.nanoTime() - t0) / 1_000_000L;

        int trivialCount = 0;
        int indepZeroRootCount = 0;
        double bestIndepLogRatio = Double.POSITIVE_INFINITY;
        boolean recoveredFactor = false;

        for (int r = 0; r < dim; r++) {
            BigInteger[] v = lll.B()[r];
            BigInteger l1Norm = ZERO;
            BigInteger[][] h = new BigInteger[k + 1][k + 1];
            for (int a = 0; a <= k; a++) {
                for (int b = 0; b <= k; b++) {
                    BigInteger entry = v[a * (k + 1) + b];
                    l1Norm = l1Norm.add(entry.abs());
                    h[a][b] = divideExact(entry, xPow[a].multiply(yPow[b]));
                }
            }

            BigInteger hVal = evalBivar(h, xStar, yStar);
            if (!hVal.mod(n).equals(ZERO)) {
                throw new AssertionError("Coron modular root invariant violated!");
            }

            BigInteger[] resPoly = exactResultantLinearY(B, x0, y0, c0, h);
            boolean isTrivial = (resPoly.length == 1 && resPoly[0].signum() == 0);
            if (isTrivial) {
                trivialCount++;
            } else {
                double logRatio = logBig(l1Norm.max(ONE)) - logBig(n);
                if (logRatio < bestIndepLogRatio) bestIndepLogRatio = logRatio;
                if (hVal.signum() == 0) {
                    indepZeroRootCount++;
                    if (evalUni(resPoly, xStar).signum() == 0) {
                        recoveredFactor = true;
                    }
                }
            }
        }

        System.out.printf("  k=%d (d=%2d) | beta=%.3f | thLog2=%+6.2f | bestIndep log2(||h||1/n)=%+6.2f | triv=%2d | indepZ=%2d | rec=%-4s | %4d ms%n",
                k, dim, beta, theoryLogRatio / Math.log(2.0),
                bestIndepLogRatio / Math.log(2.0),
                trivialCount, indepZeroRootCount, recoveredFactor ? "YES" : "NO", ms);
    }

    private static void runWall2Audit() {
        System.out.println("\n=== TEST 2 (WALL 2, Oracle-Aided): Coron Bivariate Coppersmith Audit (96-bit balanced N) ===");
        System.out.println("  Theory thresholds: k=2 -> beta_crit=0.3000 | k=3 -> beta_crit=0.2857 | k->inf -> 0.2500");
        BigInteger[] npq = generateBalancedPair(96, 20261217L);
        BigInteger N = npq[0], p = npq[1], q = npq[2];

        double[] betas = {1.0 / 6.0, 0.200, 0.250, 0.286, 0.305, 0.325, 0.350};
        System.out.println("  -- k = 2 (dim 9, k^2 = 4 trivial multiples of f) --");
        for (double beta : betas) runCoronBivariateCheck(N, p, q, 2, beta);

        System.out.println("  -- k = 3 (dim 16, k^2 = 9 trivial multiples of f) --");
        for (double beta : betas) runCoronBivariateCheck(N, p, q, 3, beta);
    }

    // -------------------------------------------------------------------------
    // 4. Utility Helpers & Startup LLL Self-Check
    // -------------------------------------------------------------------------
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
        if (qr[1].signum() != 0) {
            throw new AssertionError("Exact division failed: remainder = " + qr[1]);
        }
        return qr[0];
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

    private static void verifyIntLLL() {
        BigInteger[][] test = {
                {BigInteger.valueOf(1), BigInteger.valueOf(1), BigInteger.valueOf(1)},
                {BigInteger.valueOf(-1), BigInteger.valueOf(0), BigInteger.valueOf(2)},
                {BigInteger.valueOf(3), BigInteger.valueOf(5), BigInteger.valueOf(6)}
        };
        LllResult r = exactIntLLL(test);
        for (int i = 0; i < 3; i++) {
            for (int j = 0; j < 3; j++) {
                BigInteger acc = ZERO;
                for (int t = 0; t < 3; t++) acc = acc.add(r.U()[i][t].multiply(test[t][j]));
                if (!acc.equals(r.B()[i][j])) throw new AssertionError("LLL U*B_orig != B");
            }
        }
        System.out.println("Exact integral LLL self-check (unimodularity & Gram det) [PASS]\n");
    }

    public static void main(String[] args) {
        verifyIntLLL();
        verifyFinckePohstSelfTest();
        runWall1Audit();
        runWall1BSvpMultiScale();
        runWall2Audit();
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

    // -------------------------------------------------------------------------
    // Candidate A: Exact Fincke-Pohst SVP & Multi-Scale Wall-1 Audit (128b-384b)
    // -------------------------------------------------------------------------
    private record ExactGs(BigInteger[] d, BigInteger[][] lam) {}

    private static ExactGs computeExactGramSchmidt(BigInteger[][] B) {
        int n = B.length;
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
        return new ExactGs(d, lam);
    }

    private static double bigRatioToDouble(BigInteger num, BigInteger den) {
        if (den.signum() == 0) throw new ArithmeticException("Division by zero in bigRatioToDouble");
        if (num.signum() == 0) return 0.0;
        boolean neg = (num.signum() < 0) ^ (den.signum() < 0);
        BigInteger a = num.abs(), b = den.abs();
        int sa = Math.max(0, a.bitLength() - 60);
        int sb = Math.max(0, b.bitLength() - 60);
        double val = Math.scalb(a.shiftRight(sa).doubleValue() / b.shiftRight(sb).doubleValue(), sa - sb);
        return neg ? -val : val;
    }

    private record SvpResult(BigInteger[] vec, BigInteger[] coeffs, BigInteger normSq, int nodes, boolean complete) {}

    /**
     * Fincke-Pohst SVP enumeration on a basis B (U * B_in = B):
     * exact integer Gram-Schmidt inputs, normalized IEEE-754 double branch pruning
     * with (1 + 1e-5) relative slack, and exact BigInteger leaf-norm verification.
     */
    private static SvpResult exactFinckePohstSvp(BigInteger[][] B, BigInteger[][] U, int maxNodes) {
        int n = B.length;
        int m = B[0].length;
        ExactGs gs = computeExactGramSchmidt(B);

        // Initialize upper bound from shortest LLL row
        int bestIdx = 0;
        BigInteger bestNormSq = dot(B[0], B[0]);
        for (int i = 1; i < n; i++) {
            BigInteger ns = dot(B[i], B[i]);
            if (ns.compareTo(bestNormSq) < 0) {
                bestNormSq = ns;
                bestIdx = i;
            }
        }

        double logR2 = logBig(bestNormSq);
        double[] w = new double[n];
        double[][] mu = new double[n][n];
        boolean badWeight = false;
        for (int i = 0; i < n; i++) {
            double logBi = logBig(gs.d()[i + 1]) - logBig(gs.d()[i]);
            w[i] = Math.exp(logBi - logR2);
            if (!Double.isFinite(w[i]) || w[i] <= 0.0) {
                badWeight = true;
                break;
            }
            for (int j = 0; j < i; j++) {
                mu[i][j] = bigRatioToDouble(gs.lam()[i + 1][j + 1], gs.d()[j + 1]);
            }
        }

        final BigInteger[] bestNormHolder = {bestNormSq};
        final BigInteger[][] bestVecHolder = {B[bestIdx].clone()};
        final BigInteger[][] bestCoefHolder = {(U != null) ? U[bestIdx].clone() : null};
        final double[] scaleHolder = {1.0};
        final int[] nodesHolder = {0};
        final boolean[] truncated = {false};
        final long[] x = new long[n];

        class Enumerator {
            void dfs(int level, double partialSum, boolean hasNonZero) {
                if (nodesHolder[0] >= maxNodes) {
                    truncated[0] = true;
                    return;
                }
                nodesHolder[0]++;

                if (level < 0) {
                    if (!hasNonZero) return;
                    BigInteger[] v = new BigInteger[m];
                    Arrays.fill(v, ZERO);
                    for (int i = 0; i < n; i++) {
                        if (x[i] == 0L) continue;
                        BigInteger xi = BigInteger.valueOf(x[i]);
                        for (int c = 0; c < m; c++) {
                            if (B[i][c].signum() != 0) v[c] = v[c].add(xi.multiply(B[i][c]));
                        }
                    }
                    BigInteger ns = dot(v, v);
                    if (ns.signum() > 0 && ns.compareTo(bestNormHolder[0]) < 0) {
                        bestNormHolder[0] = ns;
                        bestVecHolder[0] = v;
                        if (U != null) {
                            int uLen = U[0].length;
                            BigInteger[] cOut = new BigInteger[uLen];
                            Arrays.fill(cOut, ZERO);
                            for (int i = 0; i < n; i++) {
                                if (x[i] == 0L) continue;
                                BigInteger xi = BigInteger.valueOf(x[i]);
                                for (int col = 0; col < uLen; col++) {
                                    if (U[i][col].signum() != 0) cOut[col] = cOut[col].add(xi.multiply(U[i][col]));
                                }
                            }
                            bestCoefHolder[0] = cOut;
                        }
                        scaleHolder[0] = Math.exp(logBig(ns) - logR2);
                    }
                    return;
                }

                double center = 0.0;
                for (int i = level + 1; i < n; i++) {
                    if (x[i] != 0L) center -= mu[i][level] * x[i];
                }
                double budget = (1.0 + 1e-5) * scaleHolder[0] - partialSum;
                if (budget < 0.0) return;

                double rad = Math.sqrt(budget / Math.max(1e-300, w[level]));
                if (!Double.isFinite(rad) || rad > 1e15) { truncated[0] = true; return; }
                long lo = (long) Math.floor(center - rad - 1e-5);
                long hi = (long) Math.ceil(center + rad + 1e-5);
                // Symmetry breaking: first nonzero coordinate from the top must be > 0
                if (!hasNonZero && lo < 0L) lo = 0L;

                long mid = Math.round(center);
                if (mid < lo) mid = lo;
                if (mid > hi) mid = hi;

                // Schnorr-Euchner zigzag around mid
                for (long step = 0; ; step++) {
                    boolean any = false;
                    if (step == 0) {
                        long cand = mid;
                        if (cand >= lo && cand <= hi) {
                            any = true;
                            double diff = cand - center;
                            double nxt = partialSum + w[level] * diff * diff;
                            if (nxt <= (1.0 + 1e-5) * scaleHolder[0]) {
                                x[level] = cand;
                                dfs(level - 1, nxt, hasNonZero || cand != 0L);
                            }
                        }
                    } else {
                        long c1 = mid + step;
                        long c2 = mid - step;
                        if (c1 <= hi) {
                            any = true;
                            double diff = c1 - center;
                            double nxt = partialSum + w[level] * diff * diff;
                            if (nxt <= (1.0 + 1e-5) * scaleHolder[0]) {
                                x[level] = c1;
                                dfs(level - 1, nxt, hasNonZero || c1 != 0L);
                            }
                        }
                        if (c2 >= lo) {
                            any = true;
                            double diff = c2 - center;
                            double nxt = partialSum + w[level] * diff * diff;
                            if (nxt <= (1.0 + 1e-5) * scaleHolder[0]) {
                                x[level] = c2;
                                dfs(level - 1, nxt, hasNonZero || c2 != 0L);
                            }
                        }
                    }
                    if (!any || truncated[0]) break;
                }
            }
        }

        if (badWeight) {
            truncated[0] = true;
        } else {
            new Enumerator().dfs(n - 1, 0.0, false);
        }
        return new SvpResult(bestVecHolder[0], bestCoefHolder[0], bestNormHolder[0], nodesHolder[0], !truncated[0]);
    }

    private static void verifyFinckePohstSelfTest() {
        java.util.Random rng = new java.util.Random(20261218L);
        for (int dim : new int[]{2, 3, 4, 5}) {
            for (int trial = 0; trial < 5; trial++) {
                BigInteger[][] A = new BigInteger[dim][dim];
                for (int i = 0; i < dim; i++) {
                    for (int j = 0; j < dim; j++) {
                        A[i][j] = BigInteger.valueOf(rng.nextInt(41) - 20);
                    }
                    A[i][i] = A[i][i].add(BigInteger.valueOf(25));
                }
                LllResult lll = exactIntLLL(A);
                SvpResult svp = exactFinckePohstSvp(lll.B(), lll.U(), 200_000);
                if (!svp.complete()) throw new AssertionError("Self-test SVP truncated!");

                // Brute-force check over [-4, 4]^dim on LLL-reduced basis
                BigInteger bfMin = dot(lll.B()[0], lll.B()[0]);
                int lim = (dim <= 4) ? 4 : 3;
                int total = 1;
                for (int i = 0; i < dim; i++) total *= (2 * lim + 1);
                for (int mask = 0; mask < total; mask++) {
                    int tmp = mask;
                    boolean nz = false;
                    BigInteger[] v = new BigInteger[dim];
                    Arrays.fill(v, ZERO);
                    for (int i = 0; i < dim; i++) {
                        int xi = (tmp % (2 * lim + 1)) - lim;
                        tmp /= (2 * lim + 1);
                        if (xi != 0) {
                            nz = true;
                            BigInteger bxi = BigInteger.valueOf(xi);
                            for (int c = 0; c < dim; c++) v[c] = v[c].add(bxi.multiply(lll.B()[i][c]));
                        }
                    }
                    if (!nz) continue;
                    BigInteger ns = dot(v, v);
                    if (ns.compareTo(bfMin) < 0) bfMin = ns;
                }
                if (!svp.normSq().equals(bfMin)) {
                    throw new AssertionError("Fincke-Pohst SVP mismatch vs brute force in dim=" + dim);
                }
            }
        }
        // Planted-short-vector test on unreduced bases (every row norm^2 >= 290 while true SVP has norm^2 == 1)
        for (int dim : new int[]{3, 4, 5, 6}) {
            BigInteger[][] planted = new BigInteger[dim][dim];
            for (int i = 0; i < dim; i++) {
                Arrays.fill(planted[i], ZERO);
                planted[i][i] = BigInteger.valueOf((i == 0) ? 1L : 17L);
            }
            // Elementary unimodular row additions (|det| = 1): r_i += r_{i+1} (i < d-1), then r_{d-1} += r_0
            for (int i = 0; i < dim - 1; i++) {
                for (int c = 0; c < dim; c++) planted[i][c] = planted[i][c].add(planted[i + 1][c]);
            }
            for (int c = 0; c < dim; c++) planted[dim - 1][c] = planted[dim - 1][c].add(planted[0][c]);

            BigInteger minRowNs = dot(planted[0], planted[0]);
            for (int i = 1; i < dim; i++) minRowNs = minRowNs.min(dot(planted[i], planted[i]));
            if (minRowNs.compareTo(BigInteger.valueOf(290)) < 0) {
                throw new AssertionError("Planted unreduced basis was not sufficiently skewed: minRowNs=" + minRowNs);
            }
            BigInteger[][] eye = new BigInteger[dim][dim];
            for (int i = 0; i < dim; i++) { Arrays.fill(eye[i], ZERO); eye[i][i] = ONE; }
            SvpResult pSvp = exactFinckePohstSvp(planted, eye, 250_000);
            if (!pSvp.complete() || !pSvp.normSq().equals(ONE)) {
                throw new AssertionError("Planted unreduced SVP test failed in dim=" + dim
                        + ": normSq=" + pSvp.normSq() + ", complete=" + pSvp.complete() + ", nodes=" + pSvp.nodes());
            }
            if (dim == 6 && pSvp.nodes() < 28) {
                throw new AssertionError("Fincke-Pohst dim-6 planted basis under-explored (pruning crippled?): nodes=" + pSvp.nodes());
            }
        }
        System.out.println("Fincke-Pohst SVP self-check (dims 2-5 vs. [-4,4]^d/[-3,3]^5 box + planted unreduced dims 3-6) [PASS]\n");
    }

    private static BigInteger[][] buildLaurentBasis(
            BigInteger N, BigInteger p0, int u, int v, BigInteger deltaInt) {
        int D = u + v;
        int shiftDelta = Math.max(1, p0.bitLength() - deltaInt.bitLength());
        int P = Math.max(64, D * shiftDelta + 64);

        BigInteger[][] A = new BigInteger[D][D];
        for (int j = 1; j <= u; j++) {
            BigInteger nPow = N.pow(j);
            for (int k = 1; k <= D; k++) {
                BigInteger coef = binom(j + k - 1, k);
                if ((k & 1) == 1) coef = coef.negate();
                BigInteger num = coef.multiply(nPow).multiply(deltaInt.pow(k)).shiftLeft(P);
                BigInteger den = p0.pow(j + k);
                A[j - 1][k - 1] = roundedDiv(num, den);
            }
        }
        for (int j = 1; j <= v; j++) {
            for (int k = 1; k <= D; k++) {
                if (k > j) {
                    A[u + j - 1][k - 1] = ZERO;
                } else {
                    BigInteger coef = binom(j, k);
                    A[u + j - 1][k - 1] = coef.multiply(p0.pow(j - k)).multiply(deltaInt.pow(k)).shiftLeft(P);
                }
            }
        }
        return A;
    }

    /** Evaluates exact Laurent error on 9-point interval scan for a given integer coefficient vector c. */
    private static BigInteger evalLaurentErrForCoeffs(
            BigInteger N, BigInteger p, BigInteger q, BigInteger p0, BigInteger deltaInt,
            int u, int v, BigInteger[] c) {
        BigInteger gp = ZERO, fermatTarget = ZERO;
        for (int j = 1; j <= u; j++) {
            gp = gp.add(c[j - 1].multiply(q.pow(j)));
            fermatTarget = fermatTarget.add(c[j - 1].multiply(N.pow(j)));
        }
        for (int j = 1; j <= v; j++) {
            gp = gp.add(c[u + j - 1].multiply(p.pow(j)));
            fermatTarget = fermatTarget.add(c[u + j - 1]);
        }
        if (!gp.subtract(fermatTarget).mod(p.subtract(ONE)).equals(ZERO)) {
            throw new AssertionError("SVP Fermat congruence mod (p-1) violated!");
        }
        BigInteger maxK = exactCeilAbsLaurentDiff(N, p0, p, u, v, c);
        for (int pt = -4; pt <= 4; pt++) {
            BigInteger x = p0.add(deltaInt.multiply(BigInteger.valueOf(pt)).divide(BigInteger.valueOf(4)));
            BigInteger err = exactCeilAbsLaurentDiff(N, p0, x, u, v, c);
            if (err.compareTo(maxK) > 0) maxK = err;
        }
        return maxK;
    }

    private static BigInteger evalLaurentBound(
            BigInteger N, BigInteger p, BigInteger q, int u, int v, BigInteger deltaInt,
            boolean useSvp, boolean[] svpCompleteFlag) {
        BigInteger p0 = p.subtract(deltaInt.divide(BigInteger.valueOf(3)));
        BigInteger[][] A = buildLaurentBasis(N, p0, u, v, deltaInt);
        LllResult lll = exactIntLLL(A);
        if (!useSvp) {
            return evalLaurentErrForCoeffs(N, p, q, p0, deltaInt, u, v, lll.U()[0]);
        }
        SvpResult svp = exactFinckePohstSvp(lll.B(), lll.U(), 250_000);
        if (!svp.complete()) {
            svpCompleteFlag[0] = false;
            throw new AssertionError("Fincke-Pohst SVP truncated for (" + u + "," + v + "); refusing silent LLL fallback");
        }
        return evalLaurentErrForCoeffs(N, p, q, p0, deltaInt, u, v, svp.coeffs());
    }

    private static double bisectLaurentGamma(
            BigInteger N, BigInteger p, BigInteger q, int u, int v, boolean useSvp, boolean[] svpCompleteFlag) {
        double lnN = logBig(N);
        double lo = 0.14, hi = 0.28;
        // Validate bracket endpoints
        for (int end = 0; end < 2; end++) {
            double gTest = (end == 0) ? lo : hi;
            BigInteger dInt = bigPowFraction(p, 1.0 - 2.0 * gTest).max(BigInteger.valueOf(16));
            BigInteger K = evalLaurentBound(N, p, q, u, v, dInt, useSvp, svpCompleteFlag);
            boolean tooLarge = logBig(K.max(ONE)) / lnN > (logBig(p) - logBig(dInt)) / lnN;
            if (end == 0 && !tooLarge) throw new AssertionError("SVP bracket lo failed for (" + u + "," + v + ")");
            if (end == 1 && tooLarge) throw new AssertionError("SVP bracket hi failed for (" + u + "," + v + ")");
        }
        for (int iter = 0; iter < 22; iter++) {
            double mid = 0.5 * (lo + hi);
            BigInteger dInt = bigPowFraction(p, 1.0 - 2.0 * mid).max(BigInteger.valueOf(16));
            BigInteger K = evalLaurentBound(N, p, q, u, v, dInt, useSvp, svpCompleteFlag);
            double logK = logBig(K.max(ONE)) / lnN;
            double logInvD = (logBig(p) - logBig(dInt)) / lnN;
            if (logK > logInvD) lo = mid;
            else hi = mid;
        }
        return 0.5 * (lo + hi);
    }

    private static void runWall1BSvpMultiScale() {
        System.out.println("\n=== TEST 1B (Oracle-Aided): Fincke-Pohst SVP (Exact GS/Leaf Norms, double Pruning) vs. LLL (128b-384b) ===");
        System.out.println("  (Compares LLL vs. Fincke-Pohst SVP against Lambda_{1,1} exponent 0.2000; reports Med & Max |SVP-LLL|, DiffCnt, and bit-gap g = (0.20 - gamma)*bits)");
        System.out.println("  Bits (n)  | Shape (u,v) | LLL Med  | SVP Med  | Med/Max |SVP-LLL| | Diff | Bit-Gap g_SVP |  ms  | Status");
        System.out.println("  ----------+-------------+----------+----------+-------------------+------+---------------+------+-----------");

        int[][] bitConfigs = {{128, 20}, {192, 10}, {256, 10}, {384, 5}};
        int[][] shapes = {{1, 1}, {2, 1}, {2, 2}, {3, 2}, {3, 3}};

        for (int[] bc : bitConfigs) {
            final int bits = bc[0];
            final int numN = bc[1];
            for (int[] sh : shapes) {
                final int u = sh[0], v = sh[1];
                long t0 = System.nanoTime();
                double[][] rows = IntStream.range(0, numN).parallel().mapToObj(idx -> {
                    BigInteger[] npq = generateBalancedPair(bits, 20261218L + bits * 1009L + u * 313L + v * 97L + idx * 7919L);
                    BigInteger N = npq[0], p = npq[1], q = npq[2];
                    boolean[] comp = {true};
                    double gLll = bisectLaurentGamma(N, p, q, u, v, false, comp);
                    double gSvp = bisectLaurentGamma(N, p, q, u, v, true, comp);
                    return new double[]{gLll, gSvp, Math.abs(gSvp - gLll), comp[0] ? 1.0 : 0.0};
                }).toArray(double[][]::new);
                long ms = (System.nanoTime() - t0) / 1_000_000L;

                double[] lllA = new double[numN], svpA = new double[numN], difA = new double[numN];
                boolean allComp = true;
                int diffCnt = 0;
                for (int i = 0; i < numN; i++) {
                    lllA[i] = rows[i][0]; svpA[i] = rows[i][1]; difA[i] = rows[i][2];
                    if (rows[i][2] > 1e-9) diffCnt++;
                    if (rows[i][3] < 0.5) allComp = false;
                }
                Arrays.sort(lllA); Arrays.sort(svpA); Arrays.sort(difA);
                double medLll = lllA[numN / 2];
                double medSvp = svpA[numN / 2];
                double medDif = difA[numN / 2];
                double maxDif = difA[numN - 1];
                double bitGap = (0.2000 - medSvp) * bits;
                System.out.printf("  %3db (%2d) |    (%d, %d)   |  %.4f  |  %.4f  |  %.5f/%.5f  | %2d/%2d|    %+6.2f b   | %4d | %s%n",
                        bits, numN, u, v, medLll, medSvp, medDif, maxDif, diffCnt, numN, bitGap, ms,
                        allComp ? "[SVP-ENUM]" : "[TRUNC]");
                System.out.flush();
            }
        }
    }

}
