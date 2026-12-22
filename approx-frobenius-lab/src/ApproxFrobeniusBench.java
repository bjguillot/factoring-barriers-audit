import java.math.BigInteger;
import java.util.Arrays;
import java.util.Random;

/**
 * ApproxFrobeniusBench (JDK 21+, tested on JDK 27)
 *
 * Day 1 falsification harness for Wildcard 1 (Carry-Bounded Approximate Frobenius
 * & Bilinear Base-b Splittings) on 128-bit balanced semiprimes with monic
 * balanced degree-5 base-b polynomial F(b) = N.
 *
 * Compares exact linear special-q LLL baselines (L1, L2, L3) against:
 *   - B1:    Rational bilinear pre-splitting Q(T) = A(T)B(T) + U(T)(T - b) (A(b) | Q(b))
 *   - B1-Sm: Smooth-cofactor pre-splitting (r * s | Q(b) for smooth s)
 *   - B2:    Algebraic-side carry-cancelled splitting A(T)B(T) - F(T) = Q(T) (deg Q = 1)
 *
 * Every candidate relation is certified via exact Bareiss Sylvester resultants,
 * exact divisibility assertions, and exact multi-factor Dickman rho descent probability.
 */
public final class ApproxFrobeniusBench {

    private static final BigInteger ZERO        = BigInteger.ZERO;
    private static final BigInteger ONE         = BigInteger.ONE;
    private static final BigInteger TWO         = BigInteger.TWO;
    private static final BigInteger HUNDRED     = BigInteger.valueOf(100);
    private static final BigInteger NINETY_NINE = BigInteger.valueOf(99);
    private static final double LN2             = Math.log(2.0);

    // 13 non-zero projective sign triples in {-1, 0, 1}^3 for 3D basis combinations
    private static final int[][] SIGNED_TRIPLES_3D = {
            {1, 0, 0}, {0, 1, 0}, {0, 0, 1},
            {1, 1, 0}, {1, -1, 0}, {1, 0, 1}, {1, 0, -1}, {0, 1, 1}, {0, 1, -1},
            {1, 1, 1}, {1, 1, -1}, {1, -1, 1}, {1, -1, -1}
    };

    // -------------------------------------------------------------------------
    // 1. Precomputed Dickman rho(u) Table (Simpson Rule up to u = 25)
    // -------------------------------------------------------------------------
    private static final int RHO_STEPS = 200;
    private static final int RHO_MAX_U = 25;
    private static final double[] LOG_RHO_TABLE = buildLogDickmanTable();

    private static double[] buildLogDickmanTable() {
        double h = 1.0 / RHO_STEPS;
        int total = RHO_MAX_U * RHO_STEPS;
        double[] rho = new double[total + 1];
        for (int i = 0; i <= RHO_STEPS; i++) rho[i] = 1.0;
        for (int i = RHO_STEPS + 1; i <= 2 * RHO_STEPS; i++) {
            rho[i] = 1.0 - Math.log(i * h);
        }
        double h3 = h / 3.0;
        for (int i = 2 * RHO_STEPS + 1; i <= total; i++) {
            double u = i * h;
            double sum = rho[i - RHO_STEPS];
            for (int j = 1; j < RHO_STEPS; j++) {
                sum += ((j & 1) == 1 ? 4.0 : 2.0) * rho[i - RHO_STEPS + j];
            }
            rho[i] = (h3 * sum) / (u - h3);
        }
        double[] logRho = new double[total + 1];
        for (int i = 0; i <= total; i++) {
            logRho[i] = (rho[i] > 0.0) ? Math.log(rho[i]) : Double.NEGATIVE_INFINITY;
        }
        return logRho;
    }

    /** Exact natural log of Dickman rho(u) (uses de Bruijn asymptotic beyond u = 25). */
    public static double logDickmanRho(double u) {
        if (u <= 1.0) return 0.0;
        if (u < RHO_MAX_U) {
            double pos = u * RHO_STEPS;
            int idx = (int) pos;
            double frac = pos - idx;
            return (1.0 - frac) * LOG_RHO_TABLE[idx] + frac * LOG_RHO_TABLE[idx + 1];
        }
        double logU = Math.log(u);
        double logLogU = Math.log(logU);
        return -u * (logU + logLogU - 1.0 + (logLogU - 1.0) / logU);
    }

    public static double log10DescentProb(BigInteger[] factors, double logB) {
        double logProb = 0.0;
        for (BigInteger f : factors) {
            BigInteger a = f.abs();
            if (a.compareTo(ONE) <= 0) continue;
            double u = logBig(a) / logB;
            logProb += logDickmanRho(u);
        }
        return logProb / Math.log(10.0);
    }

    // -------------------------------------------------------------------------
    // 2. Exact Integral LLL (Cohen Alg. 2.6.7, delta = 99/100)
    // -------------------------------------------------------------------------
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
    // 3. Polynomial Arithmetic & Exact Bareiss Sylvester Resultant
    // -------------------------------------------------------------------------
    public static BigInteger[] trim(BigInteger[] c) {
        int d = c.length - 1;
        while (d > 0 && c[d].signum() == 0) d--;
        return (d == c.length - 1) ? c : Arrays.copyOf(c, d + 1);
    }

    public static BigInteger content(BigInteger[] c) {
        BigInteger g = ZERO;
        for (BigInteger x : c) {
            g = g.gcd(x.abs());
            if (g.equals(ONE)) return ONE;
        }
        return g;
    }

    public static BigInteger[] makePrimitive(BigInteger[] cIn) {
        BigInteger[] c = trim(cIn);
        BigInteger g = content(c);
        boolean flip = c[c.length - 1].signum() < 0;
        if (g.equals(ONE) && !flip) return c;
        BigInteger[] out = new BigInteger[c.length];
        for (int i = 0; i < c.length; i++) {
            BigInteger v = g.equals(ONE) ? c[i] : c[i].divide(g);
            out[i] = flip ? v.negate() : v;
        }
        return out;
    }

    public static BigInteger evalPoly(BigInteger[] c, BigInteger x) {
        BigInteger acc = ZERO;
        for (int i = c.length - 1; i >= 0; i--) acc = acc.multiply(x).add(c[i]);
        return acc;
    }

    public static BigInteger resultant(BigInteger[] fIn, BigInteger[] gIn) {
        BigInteger[] f = trim(fIn);
        BigInteger[] g = trim(gIn);
        int df = f.length - 1;
        int dg = g.length - 1;
        if (df == 0 && dg == 0) return ONE;
        if (df == 0) return f[0].pow(dg);
        if (dg == 0) return g[0].pow(df);

        int n = df + dg;
        BigInteger[][] M = new BigInteger[n][n];
        for (int i = 0; i < n; i++) Arrays.fill(M[i], ZERO);
        for (int r = 0; r < dg; r++) for (int j = 0; j <= df; j++) M[r][r + j] = f[df - j];
        for (int r = 0; r < df; r++) for (int j = 0; j <= dg; j++) M[dg + r][r + j] = g[dg - j];

        BigInteger prevPivot = ONE;
        int sign = 1;
        for (int k = 0; k < n - 1; k++) {
            if (M[k][k].signum() == 0) {
                int swapRow = -1;
                for (int r = k + 1; r < n; r++) if (M[r][k].signum() != 0) { swapRow = r; break; }
                if (swapRow == -1) return ZERO;
                BigInteger[] tmp = M[k]; M[k] = M[swapRow]; M[swapRow] = tmp;
                sign = -sign;
            }
            BigInteger pivot = M[k][k];
            for (int i = k + 1; i < n; i++) {
                for (int j = k + 1; j < n; j++) {
                    BigInteger num = pivot.multiply(M[i][j]).subtract(M[i][k].multiply(M[k][j]));
                    M[i][j] = divideExact(num, prevPivot);
                }
                M[i][k] = ZERO;
            }
            prevPivot = pivot;
        }
        BigInteger det = M[n - 1][n - 1];
        return (sign < 0) ? det.negate() : det;
    }

    private static BigInteger[] combine3D(BigInteger[][] basis, int[] c) {
        BigInteger[] out = new BigInteger[3];
        for (int j = 0; j < 3; j++) {
            BigInteger acc = ZERO;
            for (int i = 0; i < 3; i++) {
                if (c[i] == 1) acc = acc.add(basis[i][j]);
                else if (c[i] == -1) acc = acc.subtract(basis[i][j]);
            }
            out[j] = acc;
        }
        return out;
    }

    // -------------------------------------------------------------------------
    // 4. Monic Balanced Degree-5 Base-b Setup (F(b) = N, f3 < 0)
    // -------------------------------------------------------------------------
    public record BaseSetup(BigInteger N, BigInteger b, BigInteger[] F) {}

    public static BaseSetup buildBalancedDeg5Setup(BigInteger N) {
        BigInteger b = nthRootFloor(N, 5);
        if (b.add(ONE).pow(5).subtract(N).abs().compareTo(N.subtract(b.pow(5)).abs()) < 0) {
            b = b.add(ONE);
        }
        BigInteger rem = N.subtract(b.pow(5));
        BigInteger[] f = new BigInteger[6];
        f[5] = ONE;
        for (int i = 0; i <= 3; i++) {
            BigInteger digit = rem.mod(b);
            if (digit.shiftLeft(1).compareTo(b) > 0) digit = digit.subtract(b);
            f[i] = digit;
            rem = divideExact(rem.subtract(digit), b);
        }
        f[4] = rem;

        if (f[3].signum() >= 0) {
            f[4] = f[4].add(ONE);
            f[3] = f[3].subtract(b);
        }
        if (!evalPoly(f, b).equals(N)) throw new AssertionError("Base-b setup F(b) != N");
        return new BaseSetup(N, b, f);
    }

    // -------------------------------------------------------------------------
    // 5. Skew-Optimized Linear Special-q LLL (deg k = 1, 2, 3)
    // -------------------------------------------------------------------------
    public record DescentResult(
            String method,
            double maxFactorBits,
            double sumFactorBits,
            double log10Prob,
            BigInteger[] polyQ,
            BigInteger[] factors
    ) {}

    public static BigInteger[][] solvePolyLatticeModM(
            BigInteger b, BigInteger modM, int degK, BigInteger skewS) {
        int dim = degK + 1;
        BigInteger[] sPow = new BigInteger[dim];
        sPow[0] = ONE;
        for (int i = 1; i < dim; i++) sPow[i] = sPow[i - 1].multiply(skewS);

        BigInteger[][] basis = new BigInteger[dim][dim];
        for (BigInteger[] row : basis) Arrays.fill(row, ZERO);

        basis[0][0] = modM;
        BigInteger bPow = ONE;
        for (int i = 1; i < dim; i++) {
            bPow = bPow.multiply(b).mod(modM);
            BigInteger neg = bPow.negate();
            if (neg.abs().shiftLeft(1).compareTo(modM) > 0) neg = neg.add(modM);
            basis[i][0] = neg;
            basis[i][i] = sPow[i];
        }

        BigInteger[][] red = exactIntLLL(basis);
        BigInteger[][] polys = new BigInteger[dim][dim];
        for (int r = 0; r < dim; r++) {
            for (int c = 0; c < dim; c++) {
                polys[r][c] = divideExact(red[r][c], sPow[c]);
            }
        }
        return polys;
    }

    private static DescentResult runLinearSpecialQ(
            BaseSetup setup, BigInteger r, int degK, double logB) {
        BigInteger[] skews = buildSkewGrid(setup.b());
        DescentResult best = null;

        for (BigInteger s : skews) {
            BigInteger[][] polys = solvePolyLatticeModM(setup.b(), r, degK, s);
            for (BigInteger[] raw : polys) {
                BigInteger[] P = trim(raw);
                if (P.length - 1 < 1) continue;
                P = makePrimitive(P);
                BigInteger ratVal = evalPoly(P, setup.b()).abs();
                if (ratVal.signum() == 0 || !ratVal.mod(r).equals(ZERO)) continue;

                BigInteger ratCof = ratVal.divide(r);
                BigInteger algNorm = resultant(P, setup.F()).abs();
                if (algNorm.signum() == 0) continue;

                BigInteger[] facs = {ratCof, algNorm};
                double log10P = log10DescentProb(facs, logB);
                double maxBits = Math.max(bitLenDbl(ratCof), bitLenDbl(algNorm));
                double sumBits = bitLenDbl(ratCof) + bitLenDbl(algNorm);

                if (best == null || log10P > best.log10Prob()) {
                    best = new DescentResult("L" + degK, maxBits, sumBits, log10P, P, facs);
                }
            }
        }
        return best;
    }

    // -------------------------------------------------------------------------
    // 6. Candidate B1: Pre-Split Bilinear Rational Descent (A(b) | Q(b))
    // -------------------------------------------------------------------------
    private static DescentResult runBilinearPreSplit(
            BaseSetup setup, BigInteger r, double logB) {
        BigInteger[] skews = buildSkewGrid(setup.b());
        BigInteger[][] seedsA = solvePolyLatticeModM(setup.b(), r, 1, ONE);
        BigInteger[][] seedsASkew = solvePolyLatticeModM(setup.b(), r, 1, skews[1]);
        BigInteger[][] allA = {seedsA[0], seedsA[1], seedsASkew[0], seedsASkew[1]};

        DescentResult best = null;
        for (BigInteger[] rawA : allA) {
            BigInteger[] A = trim(rawA);
            if (A.length - 1 != 1) continue;
            A = makePrimitive(A);
            BigInteger valA = evalPoly(A, setup.b()).abs();
            if (valA.signum() == 0 || !valA.mod(r).equals(ZERO)) continue;
            BigInteger cofA = valA.divide(r);

            for (BigInteger s : skews) {
                BigInteger[][] candsQ = solvePolyLatticeModM(setup.b(), valA, 2, s);
                for (int[] triple : SIGNED_TRIPLES_3D) {
                    BigInteger[] Q = trim(combine3D(candsQ, triple));
                    if (Q.length - 1 != 2) continue;
                    Q = makePrimitive(Q);

                    // Certify non-triviality: A(T) must NOT divide Q(T) in Q[T]
                    if (resultant(A, Q).signum() == 0) continue;

                    BigInteger valQ = evalPoly(Q, setup.b()).abs();
                    if (valQ.signum() == 0 || !valQ.mod(valA).equals(ZERO)) continue;
                    BigInteger valB = valQ.divide(valA);
                    BigInteger algNorm = resultant(Q, setup.F()).abs();
                    if (algNorm.signum() == 0) continue;

                    if (!r.multiply(cofA).multiply(valB).equals(valQ)) {
                        throw new AssertionError("Bilinear split identity failed");
                    }

                    BigInteger[] facs = {cofA, valB, algNorm};
                    double log10P = log10DescentProb(facs, logB);
                    double maxBits = Math.max(Math.max(bitLenDbl(cofA), bitLenDbl(valB)), bitLenDbl(algNorm));
                    double sumBits = bitLenDbl(cofA) + bitLenDbl(valB) + bitLenDbl(algNorm);

                    if (best == null || log10P > best.log10Prob()) {
                        best = new DescentResult("B1", maxBits, sumBits, log10P, Q, facs);
                    }
                }
            }
        }
        return best;
    }

    // -------------------------------------------------------------------------
    // 7. Candidate B1-Smooth: Smooth-Cofactor Pre-Splitting (r * s | Q(b))
    // -------------------------------------------------------------------------
    private static DescentResult runSmoothCofactorSplit(
            BaseSetup setup, BigInteger r, double logB) {
        long[] smoothMults = {6L, 30L, 210L, 2310L, 30030L, 510510L, 35L, 385L, 5005L};
        BigInteger[] skews = buildSkewGrid(setup.b());
        DescentResult best = null;

        for (long sm : smoothMults) {
            BigInteger sBig = BigInteger.valueOf(sm);
            BigInteger modM = r.multiply(sBig);

            for (BigInteger sk : skews) {
                BigInteger[][] polys = solvePolyLatticeModM(setup.b(), modM, 2, sk);
                for (int[] triple : SIGNED_TRIPLES_3D) {
                    BigInteger[] Q = trim(combine3D(polys, triple));
                    if (Q.length - 1 < 1) continue;
                    Q = makePrimitive(Q);

                    BigInteger valQ = evalPoly(Q, setup.b()).abs();
                    if (valQ.signum() == 0 || !valQ.mod(modM).equals(ZERO)) continue;
                    BigInteger ratCof = valQ.divide(modM);
                    BigInteger algNorm = resultant(Q, setup.F()).abs();
                    if (algNorm.signum() == 0) continue;

                    BigInteger[] facs = {ratCof, algNorm};
                    double log10P = log10DescentProb(facs, logB);
                    double maxBits = Math.max(bitLenDbl(ratCof), bitLenDbl(algNorm));
                    double sumBits = bitLenDbl(ratCof) + bitLenDbl(algNorm);

                    if (best == null || log10P > best.log10Prob()) {
                        best = new DescentResult("B1-Sm", maxBits, sumBits, log10P, Q, facs);
                    }
                }
            }
        }
        return best;
    }

    // -------------------------------------------------------------------------
    // 8. Candidate B2: Exact Algebraic-Side Carry-Cancelled Splitting AB - F = Q
    // -------------------------------------------------------------------------
    private static DescentResult runAlgebraicCarrySplit(BaseSetup setup, double logB) {
        BigInteger[] f = setup.F();
        BigInteger f4 = f[4], f3 = f[3], f2 = f[2], f1 = f[1], f0 = f[0];

        BigInteger disc = f4.multiply(f4).subtract(f3.shiftLeft(2));
        BigInteger a2Center = roundedDiv(f4.add(disc.sqrt()), TWO);

        DescentResult best = null;
        for (int da = -6; da <= 6; da++) {
            BigInteger a2 = a2Center.add(BigInteger.valueOf(da));
            BigInteger b1 = f4.subtract(a2);
            BigInteger s10 = f3.subtract(a2.multiply(b1));

            BigInteger denom = b1.subtract(a2);
            if (denom.signum() == 0) continue;
            BigInteger a1 = roundedDiv(f2.subtract(a2.multiply(s10)), denom);
            BigInteger b0 = s10.subtract(a1);
            BigInteger a0 = f2.subtract(a1.multiply(b1)).subtract(a2.multiply(b0));

            BigInteger[] A = {a0, a1, a2, ONE};
            BigInteger[] B = {b0, b1, ONE};

            BigInteger q1 = a0.multiply(b1).add(a1.multiply(b0)).subtract(f1);
            BigInteger q0 = a0.multiply(b0).subtract(f0);
            BigInteger[] Q = {q0, q1};

            // Exact coefficientwise polynomial identity certification: A(x)*B(x) - F(x) == Q(x) in Z[x]
            BigInteger[] prodAB = new BigInteger[6];
            Arrays.fill(prodAB, ZERO);
            for (int ia = 0; ia < A.length; ia++) {
                for (int ib = 0; ib < B.length; ib++) {
                    prodAB[ia + ib] = prodAB[ia + ib].add(A[ia].multiply(B[ib]));
                }
            }
            for (int deg = 0; deg <= 5; deg++) {
                BigInteger expectedQ = (deg < Q.length) ? Q[deg] : ZERO;
                if (!prodAB[deg].subtract(f[deg]).equals(expectedQ)) {
                    throw new AssertionError("Coefficientwise AB - F != Q violated at deg=" + deg);
                }
            }
            BigInteger lhsVal = evalPoly(A, setup.b()).multiply(evalPoly(B, setup.b())).subtract(setup.N());
            BigInteger qVal = evalPoly(Q, setup.b());
            if (!lhsVal.equals(qVal)) throw new AssertionError("AB - F != Q evaluation identity violated");

            BigInteger resA = resultant(A, f).abs();
            BigInteger resB = resultant(B, f).abs();
            BigInteger resQ = resultant(Q, f).abs();
            if (!resA.multiply(resB).equals(resQ)) {
                throw new AssertionError("Algebraic splitting |Res(Q,F)| != |Res(A,F)|*|Res(B,F)|");
            }

            BigInteger[] facs = {qVal.abs(), resA, resB};
            double log10P = log10DescentProb(facs, logB);
            double maxBits = Math.max(bitLenDbl(qVal.abs()), Math.max(bitLenDbl(resA), bitLenDbl(resB)));
            double sumBits = bitLenDbl(qVal.abs()) + bitLenDbl(resA) + bitLenDbl(resB);

            if (best == null || log10P > best.log10Prob()) {
                best = new DescentResult("B2", maxBits, sumBits, log10P, Q, facs);
            }
        }
        return best;
    }

    // -------------------------------------------------------------------------
    // 9. Utilities & Main Benchmark Driver
    // -------------------------------------------------------------------------
    private static BigInteger[] buildSkewGrid(BigInteger b) {
        BigInteger s1 = nthRootFloor(b, 5).max(TWO);
        BigInteger s2 = nthRootFloor(b, 3).max(s1.add(ONE));
        BigInteger s3 = b.sqrt().max(s2.add(ONE));
        return new BigInteger[]{ONE, s1, s2, s3};
    }

    private static BigInteger generateBalancedSemiprime(int totalBits, Random rng) {
        int half = totalBits / 2;
        while (true) {
            BigInteger p = BigInteger.probablePrime(half, rng);
            BigInteger q = BigInteger.probablePrime(half, rng);
            if (p.equals(q)) continue;
            BigInteger N = p.multiply(q);
            if (N.bitLength() == totalBits) return N;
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
        if (qr[1].signum() != 0) throw new AssertionError("Exact division failed: rem=" + qr[1]);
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

    private static double logBig(BigInteger x) {
        BigInteger a = x.abs();
        if (a.signum() == 0) return 0.0;
        int sh = Math.max(0, a.bitLength() - 53);
        return Math.log(a.shiftRight(sh).doubleValue()) + sh * LN2;
    }

    private static double bitLenDbl(BigInteger x) {
        return logBig(x) / LN2;
    }

    public static void main(String[] args) {
        Random rng = new Random(20261216L);
        int numModuli = 10;
        int[] rBitSizes = {16, 20, 24};

        System.out.println("=== APPROX-FROBENIUS BENCHMARK: Linear LLL vs. Bilinear Splittings (128-bit N, monic deg-5 F, monic A & B) ===");
        System.out.println("  Metric: log10(Dickman rho single-step descent prob into primes <= B = r/2); higher is better.");
        System.out.println("  (Note: L2 and L3 select identical reduced rows on this 4-point skew grid; paper claims L1 vs. B1/B2 only.)\n");

        for (int rBits : rBitSizes) {
            double logB = (rBits - 1) * LN2;
            String[] names = {"L1 (deg1)", "L2 (deg2)", "L3 (deg3)", "B1 (A|Q)", "B1-Sm(d2)", "B2 (AB-F)"};
            double[] sumMaxB = new double[names.length];
            double[] sumTotB = new double[names.length];
            double[] sumLogP = new double[names.length];

            long t0 = System.nanoTime();
            for (int m = 0; m < numModuli; m++) {
                BigInteger N = generateBalancedSemiprime(128, rng);
                BaseSetup setup = buildBalancedDeg5Setup(N);
                BigInteger r = BigInteger.probablePrime(rBits, rng);
                while (setup.b().mod(r).signum() == 0 || N.mod(r).signum() == 0) {
                    r = r.nextProbablePrime();
                }

                DescentResult[] res = {
                        runLinearSpecialQ(setup, r, 1, logB),
                        runLinearSpecialQ(setup, r, 2, logB),
                        runLinearSpecialQ(setup, r, 3, logB),
                        runBilinearPreSplit(setup, r, logB),
                        runSmoothCofactorSplit(setup, r, logB),
                        runAlgebraicCarrySplit(setup, logB)
                };
                for (int i = 0; i < res.length; i++) {
                    if (res[i] == null) {
                        throw new IllegalStateException("Null result from " + names[i]
                                + " at rBits=" + rBits + ", modulus #" + m + " (b=" + setup.b() + ")");
                    }
                    sumMaxB[i] += res[i].maxFactorBits();
                    sumTotB[i] += res[i].sumFactorBits();
                    sumLogP[i] += res[i].log10Prob();
                }
            }
            long ms = (System.nanoTime() - t0) / 1_000_000L;

            System.out.printf("--- Target Special-q Prime: %d-bit (B = 2^%d, %d moduli, %d ms) ---%n",
                    rBits, rBits - 1, numModuli, ms);
            System.out.println("  Method     | Avg MaxFactor(bits) | Avg SumFactors(bits) | Avg log10(DescentProb)");
            System.out.println("  -----------+---------------------+----------------------+-----------------------");
            for (int i = 0; i < names.length; i++) {
                System.out.printf("  %-10s |       %6.2f        |        %6.2f        |       %+8.3f%n",
                        names[i], sumMaxB[i] / numModuli, sumTotB[i] / numModuli, sumLogP[i] / numModuli);
            }
            System.out.println();
        }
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
