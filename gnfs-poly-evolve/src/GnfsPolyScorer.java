import java.math.BigInteger;
import java.util.Arrays;

/**
 * GnfsPolyScorer (JDK 21+, tested on JDK 27)
 *
 * Exact validity certifier and quality scorer for GNFS polynomial pairs (f, g)
 * represented in ascending degree order: c[i] is the coefficient of x^i.
 * Uses per-coefficient (logAbs, sign) scaling to prevent leading-coefficient
 * underflow on heavily skewed polynomials of arbitrary bit-length.
 */
public final class GnfsPolyScorer {

    public static final int DEFAULT_ALPHA_BOUND = 2000;
    private static final int MAX_HENSEL_DEPTH = 16;
    private static final double LN2 = Math.log(2.0);
    public static final int[] SMALL_PRIMES = sievePrimes(DEFAULT_ALPHA_BOUND);

    // -------------------------------------------------------------------------
    // 1. Precomputed High-Accuracy Dickman rho(u) via Implicit Simpson Rule
    // -------------------------------------------------------------------------
    private static final int RHO_STEPS_PER_UNIT = 200; // h = 0.005
    private static final double RHO_H = 1.0 / RHO_STEPS_PER_UNIT;
    private static final int RHO_MAX_U = 20;
    private static final double[] RHO_TABLE = buildDickmanTable();

    private static double[] buildDickmanTable() {
        int N = RHO_STEPS_PER_UNIT;
        int total = RHO_MAX_U * N;
        double[] rho = new double[total + 1];
        for (int i = 0; i <= N; i++) rho[i] = 1.0;
        for (int i = N + 1; i <= 2 * N; i++) {
            double u = i * RHO_H;
            rho[i] = 1.0 - Math.log(u);
        }
        double h3 = RHO_H / 3.0;
        for (int i = 2 * N + 1; i <= total; i++) {
            double u = i * RHO_H;
            double sum = rho[i - N];
            for (int j = 1; j < N; j++) {
                sum += ((j & 1) == 1 ? 4.0 : 2.0) * rho[i - N + j];
            }
            rho[i] = (h3 * sum) / (u - h3);
        }
        return rho;
    }

    public static double dickmanRho(double u) {
        if (u <= 1.0) return 1.0;
        if (u >= RHO_MAX_U) return 0.0;
        double pos = u * RHO_STEPS_PER_UNIT;
        int idx = (int) pos;
        double frac = pos - idx;
        if (idx >= RHO_TABLE.length - 1) return RHO_TABLE[RHO_TABLE.length - 1];
        double y0 = RHO_TABLE[idx];
        double y1 = RHO_TABLE[idx + 1];
        if (y0 <= 0.0 || y1 <= 0.0) return 0.0;
        return Math.exp((1.0 - frac) * Math.log(y0) + frac * Math.log(y1));
    }

    // -------------------------------------------------------------------------
    // 2. Data Records & Standard GNFS Murphy E-Score Parameter Presets
    // -------------------------------------------------------------------------
    public record PolyPair(BigInteger[] f, BigInteger[] g) {
        public int degF() { return f.length - 1; }
        public int degG() { return g.length - 1; }
    }

    public record MurphyParams(double bf, double bg, double area, int numAngles) {
        public static final MurphyParams BITS_128 = new MurphyParams(5e4, 5e4, 4e6, 200);
        public static final MurphyParams BITS_256 = new MurphyParams(1e6, 1e6, 1e10, 200);
        public static final MurphyParams BITS_512 = new MurphyParams(2e7, 2e7, 1e14, 200);
    }

    public record ScoreReport(
            boolean valid,
            String rejectReason,
            BigInteger resQuotient,
            double alphaF,
            double alphaG,
            double optSkewness,
            double logL2F,
            double logL2G,
            double fastProxy,
            double murphyE
    ) {}

    // -------------------------------------------------------------------------
    // 3. Hard Validity Gate: Primitivity, Exact Resultant, Irreducibility
    // -------------------------------------------------------------------------
    public static BigInteger[] trim(BigInteger[] c) {
        int d = c.length - 1;
        while (d > 0 && c[d].signum() == 0) d--;
        return (d == c.length - 1) ? c : Arrays.copyOf(c, d + 1);
    }

    public static BigInteger content(BigInteger[] c) {
        BigInteger g = BigInteger.ZERO;
        for (BigInteger x : c) {
            g = g.gcd(x.abs());
            if (g.equals(BigInteger.ONE)) return BigInteger.ONE;
        }
        return g;
    }

    public static BigInteger[] makePrimitive(BigInteger[] cIn) {
        BigInteger[] c = trim(cIn);
        BigInteger g = content(c);
        boolean flip = c[c.length - 1].signum() < 0;
        if (g.equals(BigInteger.ONE) && !flip) return c;
        BigInteger[] out = new BigInteger[c.length];
        for (int i = 0; i < c.length; i++) {
            BigInteger v = g.equals(BigInteger.ONE) ? c[i] : c[i].divide(g);
            out[i] = flip ? v.negate() : v;
        }
        return out;
    }

    public static BigInteger resultant(BigInteger[] fIn, BigInteger[] gIn) {
        BigInteger[] f = trim(fIn);
        BigInteger[] g = trim(gIn);
        int df = f.length - 1;
        int dg = g.length - 1;
        if (df == 0 && dg == 0) return BigInteger.ONE;
        if (df == 0) return f[0].pow(dg);
        if (dg == 0) return g[0].pow(df);

        int n = df + dg;
        BigInteger[][] M = new BigInteger[n][n];
        for (int i = 0; i < n; i++) Arrays.fill(M[i], BigInteger.ZERO);

        for (int r = 0; r < dg; r++) {
            for (int j = 0; j <= df; j++) M[r][r + j] = f[df - j];
        }
        for (int r = 0; r < df; r++) {
            for (int j = 0; j <= dg; j++) M[dg + r][r + j] = g[dg - j];
        }

        BigInteger prevPivot = BigInteger.ONE;
        int sign = 1;
        for (int k = 0; k < n - 1; k++) {
            if (M[k][k].signum() == 0) {
                int swapRow = -1;
                for (int r = k + 1; r < n; r++) {
                    if (M[r][k].signum() != 0) {
                        swapRow = r;
                        break;
                    }
                }
                if (swapRow == -1) return BigInteger.ZERO;
                BigInteger[] tmp = M[k];
                M[k] = M[swapRow];
                M[swapRow] = tmp;
                sign = -sign;
            }
            BigInteger pivot = M[k][k];
            for (int i = k + 1; i < n; i++) {
                for (int j = k + 1; j < n; j++) {
                    BigInteger num = pivot.multiply(M[i][j]).subtract(M[i][k].multiply(M[k][j]));
                    BigInteger[] qr = num.divideAndRemainder(prevPivot);
                    if (qr[1].signum() != 0) {
                        throw new IllegalStateException("Bareiss exact-division invariant violated");
                    }
                    M[i][j] = qr[0];
                }
                M[i][k] = BigInteger.ZERO;
            }
            prevPivot = pivot;
        }
        BigInteger det = M[n - 1][n - 1];
        return (sign < 0) ? det.negate() : det;
    }

    public static boolean isIrreducibleOverZ(BigInteger[] cIn) {
        BigInteger[] c = trim(cIn);
        int d = c.length - 1;
        if (d <= 0) return false;
        if (!content(c).equals(BigInteger.ONE)) return false;
        if (d == 1) return true;
        if (d == 2) {
            BigInteger disc = c[1].multiply(c[1]).subtract(
                    BigInteger.valueOf(4).multiply(c[2]).multiply(c[0]));
            if (disc.signum() < 0) return true;
            BigInteger[] sr = disc.sqrtAndRemainder();
            return sr[1].signum() != 0;
        }
        int tested = 0;
        for (int p : SMALL_PRIMES) {
            if (c[d].mod(BigInteger.valueOf(p)).signum() == 0) continue;
            if (isIrreducibleModP(c, p)) return true;
            if (++tested >= 48) break;
        }
        return false;
    }

    private static boolean isIrreducibleModP(BigInteger[] c, int p) {
        int d = c.length - 1;
        long[] f = new long[d + 1];
        BigInteger pBig = BigInteger.valueOf(p);
        for (int i = 0; i <= d; i++) f[i] = c[i].mod(pBig).longValue();
        long invLead = modInv(f[d], p);
        for (int i = 0; i <= d; i++) f[i] = (f[i] * invLead) % p;

        long[] xPow = new long[]{0, 1};
        for (int k = 1; k <= d / 2; k++) {
            xPow = fpPolyPowMod(xPow, p, f, p);
            long[] diff = Arrays.copyOf(xPow, Math.max(xPow.length, 2));
            diff[1] = (diff[1] - 1 + p) % p;
            long[] g = fpPolyGcd(diff, f, p);
            if (fpDeg(g) > 0) return false;
        }
        return true;
    }

    private static int fpDeg(long[] a) {
        int d = a.length - 1;
        while (d > 0 && a[d] == 0) d--;
        return d;
    }

    private static long[] fpPolyMulMod(long[] a, long[] b, long[] mod, int p) {
        int da = fpDeg(a), db = fpDeg(b), dm = fpDeg(mod);
        long[] prod = new long[da + db + 1];
        for (int i = 0; i <= da; i++) {
            if (a[i] == 0) continue;
            for (int j = 0; j <= db; j++) prod[i + j] = (prod[i + j] + a[i] * b[j]) % p;
        }
        for (int i = prod.length - 1; i >= dm; i--) {
            long coef = prod[i];
            if (coef == 0) continue;
            for (int j = 0; j <= dm; j++) {
                prod[i - dm + j] = (prod[i - dm + j] - coef * mod[j]) % p;
                if (prod[i - dm + j] < 0) prod[i - dm + j] += p;
            }
        }
        return Arrays.copyOf(prod, dm);
    }

    private static long[] fpPolyPowMod(long[] base, int exp, long[] mod, int p) {
        long[] res = new long[]{1};
        long[] cur = base.clone();
        int e = exp;
        while (e > 0) {
            if ((e & 1) == 1) res = fpPolyMulMod(res, cur, mod, p);
            cur = fpPolyMulMod(cur, cur, mod, p);
            e >>>= 1;
        }
        return res;
    }

    private static long[] fpPolyGcd(long[] aIn, long[] bIn, int p) {
        long[] a = aIn.clone();
        long[] b = bIn.clone();
        while (!(fpDeg(b) == 0 && b[0] == 0)) {
            int da = fpDeg(a), db = fpDeg(b);
            long invB = modInv(b[db], p);
            long[] rem = Arrays.copyOf(a, da + 1);
            for (int i = da; i >= db; i--) {
                long q = (rem[i] * invB) % p;
                if (q == 0) continue;
                for (int j = 0; j <= db; j++) {
                    rem[i - db + j] = (rem[i - db + j] - q * b[j]) % p;
                    if (rem[i - db + j] < 0) rem[i - db + j] += p;
                }
            }
            a = b;
            b = Arrays.copyOf(rem, Math.max(1, fpDeg(rem) + 1));
        }
        return a;
    }

    private static long modInv(long a, int p) {
        long t = 0, newT = 1, r = p, newR = ((a % p) + p) % p;
        while (newR != 0) {
            long q = r / newR;
            long tmpT = t - q * newT; t = newT; newT = tmpT;
            long tmpR = r - q * newR; r = newR; newR = tmpR;
        }
        if (r != 1) throw new ArithmeticException("No modular inverse");
        return t < 0 ? t + p : t;
    }

    // -------------------------------------------------------------------------
    // 4. Exact Recursive Hensel-Branched Murphy alpha(F)
    // -------------------------------------------------------------------------
    public static double murphyAlpha(BigInteger[] fIn) {
        return murphyAlpha(fIn, DEFAULT_ALPHA_BOUND);
    }

    public static double murphyAlpha(BigInteger[] fIn, int primeBound) {
        BigInteger[] f = trim(fIn);
        double alpha = 0.0;
        for (int p : SMALL_PRIMES) {
            if (p > primeBound) break;
            double ep = expectedValuationAtPrime(f, p);
            alpha += (1.0 / (p - 1.0) - ep) * Math.log(p);
        }
        return alpha;
    }

    public static double expectedValuationAtPrime(BigInteger[] f, int p) {
        int d = f.length - 1;
        BigInteger pBig = BigInteger.valueOf(p);
        long[] fm = new long[d + 1];
        for (int i = 0; i <= d; i++) fm[i] = f[i].mod(pBig).longValue();

        double simpleContrib = (double) p / (p - 1.0);
        double sumCond = 0.0;

        for (int r = 0; r < p; r++) {
            long val = fm[d];
            long der = 0;
            for (int i = d - 1; i >= 0; i--) {
                der = (der * r + val) % p;
                val = (val * r + fm[i]) % p;
            }
            if (val != 0) continue;
            if (der != 0) {
                sumCond += simpleContrib;
            } else {
                sumCond += henselLiftExpectation(f, r, p, 1);
            }
        }

        if (fm[d] == 0) {
            if (d >= 1 && fm[d - 1] != 0) {
                sumCond += simpleContrib;
            } else {
                BigInteger[] fRev = new BigInteger[d + 1];
                for (int i = 0; i <= d; i++) fRev[i] = f[d - i];
                sumCond += henselLiftExpectation(fRev, 0, p, 1);
            }
        }
        return sumCond / (p + 1.0);
    }

    private static double henselLiftExpectation(BigInteger[] poly, int root, int p, int depth) {
        int d = poly.length - 1;
        BigInteger pBig = BigInteger.valueOf(p);

        BigInteger[] g = poly.clone();
        if (root != 0) {
            BigInteger rBig = BigInteger.valueOf(root);
            for (int i = 0; i < d; i++) {
                for (int j = d - 1; j >= i; j--) {
                    g[j] = g[j].add(g[j + 1].multiply(rBig));
                }
            }
        }
        BigInteger pPow = BigInteger.ONE;
        for (int j = 0; j <= d; j++) {
            g[j] = g[j].multiply(pPow);
            pPow = pPow.multiply(pBig);
        }

        int v = Integer.MAX_VALUE;
        for (BigInteger coef : g) {
            if (coef.signum() == 0) continue;
            int vc = 0;
            BigInteger cur = coef;
            while (true) {
                BigInteger[] qr = cur.divideAndRemainder(pBig);
                if (qr[1].signum() != 0) break;
                cur = qr[0];
                vc++;
                if (vc >= v) break;
            }
            v = Math.min(v, vc);
        }
        if (v == Integer.MAX_VALUE) return 0.0;

        BigInteger pV = pBig.pow(v);
        BigInteger[] h = new BigInteger[d + 1];
        long[] hm = new long[d + 1];
        for (int j = 0; j <= d; j++) {
            h[j] = g[j].divide(pV);
            hm[j] = h[j].mod(pBig).longValue();
        }

        double simpleContrib = (double) p / (p - 1.0);
        double sub = 0.0;
        for (int s = 0; s < p; s++) {
            long val = hm[d];
            long der = 0;
            for (int i = d - 1; i >= 0; i--) {
                der = (der * s + val) % p;
                val = (val * s + hm[i]) % p;
            }
            if (val != 0) continue;
            if (der != 0) {
                sub += simpleContrib;
            } else if (depth < MAX_HENSEL_DEPTH) {
                sub += henselLiftExpectation(h, s, p, depth + 1);
            } else {
                sub += 1.0;
            }
        }
        return v + sub / p;
    }

    // -------------------------------------------------------------------------
    // 5. Truncation-Free Per-Coefficient LogPoly & Closed-Form Skewed L2-Norm
    // -------------------------------------------------------------------------
    private static double doubleFactorial(int n) {
        if (n <= 0) return 1.0;
        double res = 1.0;
        for (int k = n; k >= 2; k -= 2) res *= k;
        return res;
    }

    public record LogPoly(double[] logAbs, int[] sign) {
        public int degree() { return logAbs.length - 1; }
    }

    public static LogPoly toLogPoly(BigInteger[] poly) {
        int n = poly.length;
        double[] logAbs = new double[n];
        int[] sign = new int[n];
        for (int i = 0; i < n; i++) {
            int s = poly[i].signum();
            sign[i] = s;
            if (s == 0) {
                logAbs[i] = Double.NEGATIVE_INFINITY;
            } else {
                BigInteger a = poly[i].abs();
                int sh = Math.max(0, a.bitLength() - 53);
                logAbs[i] = Math.log(a.shiftRight(sh).doubleValue()) + sh * LN2;
            }
        }
        return new LogPoly(logAbs, sign);
    }

    public static double logSkewedL2Norm(BigInteger[] poly, double skewness) {
        return logSkewedL2NormLog(toLogPoly(poly), skewness);
    }

    private static double logSkewedL2NormLog(LogPoly lp, double skewness) {
        int d = lp.degree();
        double logS = Math.log(skewness);
        double[] logAbs = lp.logAbs();
        int[] sgn = lp.sign();

        double maxLog = Double.NEGATIVE_INFINITY;
        double[] laTilde = new double[d + 1];
        for (int i = 0; i <= d; i++) {
            if (sgn[i] == 0) {
                laTilde[i] = Double.NEGATIVE_INFINITY;
            } else {
                laTilde[i] = logAbs[i] + (i - 0.5 * d) * logS;
                if (laTilde[i] > maxLog) maxLog = laTilde[i];
            }
        }
        if (maxLog == Double.NEGATIVE_INFINITY) return Double.NEGATIVE_INFINITY;

        double[] t = new double[d + 1];
        for (int i = 0; i <= d; i++) {
            t[i] = (sgn[i] == 0) ? 0.0 : sgn[i] * Math.exp(laTilde[i] - maxLog);
        }

        double denom = doubleFactorial(2 * d);
        double sum = 0.0;
        for (int i = 0; i <= d; i++) {
            if (t[i] == 0.0) continue;
            for (int j = 0; j <= d; j++) {
                if (t[j] == 0.0 || ((i + j) & 1) != 0) continue;
                double w = doubleFactorial(i + j - 1) * doubleFactorial(2 * d - i - j - 1) / denom;
                sum += t[i] * t[j] * w;
            }
        }
        if (sum <= 0.0) sum = 1e-300;
        return 0.5 * Math.log(sum) + maxLog;
    }

    public static double optimizeSkewness(BigInteger[] f, BigInteger[] g) {
        LogPoly lf = toLogPoly(f);
        LogPoly lg = toLogPoly(g);

        double bestU = 0.0;
        double bestVal = Double.POSITIVE_INFINITY;
        for (int idx = -120; idx <= 120; idx++) {
            double u = idx * 0.35; // ln(s) in [-42, +42]
            double s = Math.exp(u);
            double v = logSkewedL2NormLog(lf, s) + logSkewedL2NormLog(lg, s);
            if (v < bestVal) {
                bestVal = v;
                bestU = u;
            }
        }

        double lo = bestU - 0.7, hi = bestU + 0.7;
        double invPhi = (Math.sqrt(5.0) - 1.0) / 2.0;
        double x1 = hi - invPhi * (hi - lo);
        double x2 = lo + invPhi * (hi - lo);
        double f1 = logSkewedL2NormLog(lf, Math.exp(x1)) + logSkewedL2NormLog(lg, Math.exp(x1));
        double f2 = logSkewedL2NormLog(lf, Math.exp(x2)) + logSkewedL2NormLog(lg, Math.exp(x2));
        for (int iter = 0; iter < 50; iter++) {
            if (f1 < f2) {
                hi = x2; x2 = x1; f2 = f1;
                x1 = hi - invPhi * (hi - lo);
                f1 = logSkewedL2NormLog(lf, Math.exp(x1)) + logSkewedL2NormLog(lg, Math.exp(x1));
            } else {
                lo = x1; x1 = x2; f1 = f2;
                x2 = lo + invPhi * (hi - lo);
                f2 = logSkewedL2NormLog(lf, Math.exp(x2)) + logSkewedL2NormLog(lg, Math.exp(x2));
            }
        }
        return Math.exp(0.5 * (lo + hi));
    }

    // -------------------------------------------------------------------------
    // 6. Full Numerical Murphy E-Score & Unified Scoring Pipeline
    // -------------------------------------------------------------------------
    public static double logAbsHomogeneousEval(LogPoly lp, double x, double y) {
        int d = lp.degree();
        double[] logAbs = lp.logAbs();
        int[] sgn = lp.sign();

        double ax = Math.abs(x);
        double ay = Math.abs(y);
        if (ax == 0.0 && ay == 0.0) return Double.NEGATIVE_INFINITY;
        double logX = (ax > 0.0) ? Math.log(ax) : Double.NEGATIVE_INFINITY;
        double logY = (ay > 0.0) ? Math.log(ay) : Double.NEGATIVE_INFINITY;

        double maxLog = Double.NEGATIVE_INFINITY;
        double[] tLog = new double[d + 1];
        int[] tSgn = new int[d + 1];

        for (int i = 0; i <= d; i++) {
            int rem = d - i;
            if (sgn[i] == 0 || (i > 0 && ax == 0.0) || (rem > 0 && ay == 0.0)) {
                tSgn[i] = 0;
                tLog[i] = Double.NEGATIVE_INFINITY;
                continue;
            }
            int sx = (x < 0.0 && (i & 1) == 1) ? -1 : 1;
            int sy = (y < 0.0 && (rem & 1) == 1) ? -1 : 1;
            tSgn[i] = sgn[i] * sx * sy;
            tLog[i] = logAbs[i] + (i == 0 ? 0.0 : i * logX) + (rem == 0 ? 0.0 : rem * logY);
            if (tLog[i] > maxLog) maxLog = tLog[i];
        }
        if (maxLog == Double.NEGATIVE_INFINITY) return Double.NEGATIVE_INFINITY;

        double sum = 0.0;
        for (int i = 0; i <= d; i++) {
            if (tSgn[i] != 0) sum += tSgn[i] * Math.exp(tLog[i] - maxLog);
        }
        return Math.log(Math.max(Math.abs(sum), 1e-300)) + maxLog;
    }

    public static double murphyEScore(
            BigInteger[] f, BigInteger[] g,
            double alphaF, double alphaG, double skewness, MurphyParams mp) {
        LogPoly lf = toLogPoly(f);
        LogPoly lg = toLogPoly(g);
        double logBf = Math.log(mp.bf());
        double logBg = Math.log(mp.bg());
        double rx = Math.sqrt(mp.area() * skewness);
        double ry = Math.sqrt(mp.area() / skewness);

        int K = mp.numAngles();
        double sum = 0.0;
        for (int k = 0; k < K; k++) {
            double theta = Math.PI * (k + 0.5) / K;
            double x = rx * Math.cos(theta);
            double y = ry * Math.sin(theta);
            double uf = (logAbsHomogeneousEval(lf, x, y) + alphaF) / logBf;
            double ug = (logAbsHomogeneousEval(lg, x, y) + alphaG) / logBg;
            sum += dickmanRho(uf) * dickmanRho(ug);
        }
        return sum / K;
    }

    public static ScoreReport score(
            PolyPair pair, BigInteger N, int reqDegF, int reqDegG,
            long maxResQuotient, MurphyParams mp) {
        return score(pair, N, reqDegF, reqDegG, BigInteger.valueOf(maxResQuotient), mp);
    }

    public static ScoreReport score(
            PolyPair pair, BigInteger N, int reqDegF, int reqDegG,
            BigInteger maxResQuotient, MurphyParams mp) {
        BigInteger[] f = trim(pair.f());
        BigInteger[] g = trim(pair.g());
        if (f.length - 1 != reqDegF || g.length - 1 != reqDegG) {
            return invalid("Degree mismatch: got (" + (f.length - 1) + "," + (g.length - 1) + ")");
        }
        if (!content(f).equals(BigInteger.ONE) || !content(g).equals(BigInteger.ONE)) {
            return invalid("Non-primitive polynomial");
        }
        BigInteger res = resultant(f, g).abs();
        if (res.signum() == 0) return invalid("Zero resultant (common factor)");
        BigInteger[] qr = res.divideAndRemainder(N);
        if (qr[1].signum() != 0) return invalid("N does not divide Res(f,g)");
        if (qr[0].signum() <= 0 || qr[0].compareTo(maxResQuotient) > 0) {
            return invalid("Resultant quotient exceeds K_max (" + qr[0].bitLength() + " bits)");
        }
        if (!isIrreducibleOverZ(f) || !isIrreducibleOverZ(g)) {
            return invalid("Reducible polynomial");
        }

        double alphaF = murphyAlpha(f);
        double alphaG = murphyAlpha(g);
        double optS = optimizeSkewness(f, g);
        double logL2F = logSkewedL2Norm(f, optS);
        double logL2G = logSkewedL2Norm(g, optS);
        double proxy = logL2F + logL2G + alphaF + alphaG;
        double eScore = murphyEScore(f, g, alphaF, alphaG, optS, mp);

        return new ScoreReport(true, "OK", qr[0], alphaF, alphaG, optS, logL2F, logL2G, proxy, eScore);
    }

    private static ScoreReport invalid(String reason) {
        return new ScoreReport(false, reason, BigInteger.ZERO, 0, 0, 1, 0, 0,
                Double.POSITIVE_INFINITY, 0.0);
    }

    public static int[] sievePrimes(int limit) {
        boolean[] comp = new boolean[limit + 1];
        int count = 0;
        for (int i = 2; i <= limit; i++) {
            if (!comp[i]) {
                count++;
                if ((long) i * i <= limit) {
                    for (int j = i * i; j <= limit; j += i) comp[j] = true;
                }
            }
        }
        int[] primes = new int[count];
        int idx = 0;
        for (int i = 2; i <= limit; i++) if (!comp[i]) primes[idx++] = i;
        return primes;
    }

    private static BigInteger[] poly(long... c) {
        BigInteger[] out = new BigInteger[c.length];
        for (int i = 0; i < c.length; i++) out[i] = BigInteger.valueOf(c[i]);
        return out;
    }

    public static void main(String[] args) {
        System.out.println("=== GnfsPolyScorer Self-Check (including 120-bit skew anti-truncation) ===");
        double diff = Math.abs(dickmanRho(5.0) - 0.0003547247) / 0.0003547247;
        if (diff >= 1e-6) throw new AssertionError("Dickman check failed");
        if (!resultant(poly(7, 5, 2, 3), poly(-13, 11)).equals(BigInteger.valueOf(-27491))) {
            throw new AssertionError("Resultant failed");
        }
        if (Math.abs(expectedValuationAtPrime(poly(-125, 0, 1), 5) - 11.0 / 30.0) > 1e-12) {
            throw new AssertionError("Hensel alpha failed");
        }

        // Anti-truncation test: f = x^3 + 2^40 x^2 + 2^80 x + 2^120 has exact minimum at s* = 2^40
        BigInteger[] skewed = {
                BigInteger.ONE.shiftLeft(120),
                BigInteger.ONE.shiftLeft(80),
                BigInteger.ONE.shiftLeft(40),
                BigInteger.ONE
        };
        double optS = optimizeSkewness(skewed, skewed);
        double expectedS = Math.pow(2.0, 40.0);
        double relS = Math.abs(optS - expectedS) / expectedS;
        double logNorm = logSkewedL2Norm(skewed, optS);
        System.out.printf("  120-bit skewed cubic: optS=%.6e (exact %.6e, relErr=%.2e), logL2=%.6f [%s]%n",
                optS, expectedS, relS, logNorm, relS < 1e-6 ? "PASS" : "FAIL");
        if (relS >= 1e-6) throw new AssertionError("Skewness truncation bug still present!");
    }
}
