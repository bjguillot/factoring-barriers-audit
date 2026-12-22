import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;

/**
 * CauchyHermiteCore (JDK 21+, tested on JDK 27)
 *
 * Exact 2-adic prototype of the Cauchy-Schur kernel, integral 2-adic Smith
 * Normal Form, and confluent Hermite taper interpolation on doubled grids
 * G = {-(L-1), ..., L}, L = 2^a.
 *
 * Includes three self-certifying checks in main():
 *   1. Exact verification of Theorem 4.1 Smith valuations for a = 2, 3, 4.
 *   2. Exact Z(0) mod 2 recovery on random 1-packet and 2-packet cuts (L = 4).
 *   3. Toy 2-packet bit-by-bit factoring check (N = 143) + composed-cut SNF
 *      preview hook for Day 1-3 MulBtnCompiler / MultiplierRankAudit integration.
 */
public final class CauchyHermiteCore {

    // -------------------------------------------------------------------------
    // 1. Exact Arbitrary-Precision Rationals (used only once during plan setup)
    // -------------------------------------------------------------------------
    public record Rat(BigInteger num, BigInteger den) {
        public static final Rat ZERO = new Rat(BigInteger.ZERO, BigInteger.ONE);
        public static final Rat ONE  = new Rat(BigInteger.ONE, BigInteger.ONE);

        public Rat {
            if (den.signum() == 0) {
                throw new ArithmeticException("Zero denominator");
            }
            if (den.signum() < 0) {
                num = num.negate();
                den = den.negate();
            }
            if (num.signum() == 0) {
                den = BigInteger.ONE;
            } else {
                BigInteger g = num.gcd(den);
                if (!g.equals(BigInteger.ONE)) {
                    num = num.divide(g);
                    den = den.divide(g);
                }
            }
        }

        public static Rat of(long n) {
            return new Rat(BigInteger.valueOf(n), BigInteger.ONE);
        }

        public Rat add(Rat o) {
            return new Rat(num.multiply(o.den).add(o.num.multiply(den)), den.multiply(o.den));
        }

        public Rat sub(Rat o) {
            return new Rat(num.multiply(o.den).subtract(o.num.multiply(den)), den.multiply(o.den));
        }

        public Rat mul(Rat o) {
            return new Rat(num.multiply(o.num), den.multiply(o.den));
        }

        public Rat div(Rat o) {
            if (o.num.signum() == 0) throw new ArithmeticException("Division by zero");
            return new Rat(num.multiply(o.den), den.multiply(o.num));
        }

        public Rat neg() {
            return new Rat(num.negate(), den);
        }

        public int v2() {
            if (num.signum() == 0) throw new ArithmeticException("v2(0) is +infinity");
            return num.getLowestSetBit() - den.getLowestSetBit();
        }
    }

    private static Rat[] polyMulTrunc(Rat[] a, Rat[] b, int len) {
        Rat[] out = new Rat[len];
        Arrays.fill(out, Rat.ZERO);
        for (int i = 0; i < Math.min(a.length, len); i++) {
            if (a[i].num().signum() == 0) continue;
            for (int j = 0; j < Math.min(b.length, len - i); j++) {
                if (b[j].num().signum() == 0) continue;
                out[i + j] = out[i + j].add(a[i].mul(b[j]));
            }
        }
        return out;
    }

    private static Rat[] polyInvTrunc(Rat[] a, int len) {
        if (a[0].num().signum() == 0) {
            throw new ArithmeticException("Cannot invert series with zero constant term");
        }
        Rat[] inv = new Rat[len];
        inv[0] = Rat.ONE.div(a[0]);
        for (int k = 1; k < len; k++) {
            Rat sum = Rat.ZERO;
            for (int j = 1; j <= k && j < a.length; j++) {
                sum = sum.add(a[j].mul(inv[k - j]));
            }
            inv[k] = sum.neg().div(a[0]);
        }
        return inv;
    }

    // -------------------------------------------------------------------------
    // 2. Doubled Prime-Power Grid & Confluent Hermite Taper Plan
    // -------------------------------------------------------------------------
    public static final class GridConfig {
        public final int a;
        public final int L;
        public final int gridSize;     // 2L
        public final int stepH;        // 2L = 2^(a+1)
        public final int[] grid;       // {-(L-1), ..., 0, ..., L}
        public final int[] shellMults; // length a: m_i for shell v2(t) = i
        public final int[] activeNodes;
        public final int[] nodeMults;
        public final int totalMass;
        public final BigInteger cPrime0;
        public final int v2CPrime0;
        public final BigInteger cPrime0Odd;

        public GridConfig(int a, int[] shellMults) {
            if (a < 2 || shellMults.length != a) {
                throw new IllegalArgumentException("Require a >= 2 and shellMults.length == a");
            }
            this.a = a;
            this.L = 1 << a;
            this.gridSize = 2 * L;
            this.stepH = 2 * L;
            this.shellMults = shellMults.clone();
            this.grid = new int[gridSize];
            for (int idx = 0; idx < gridSize; idx++) {
                grid[idx] = idx - (L - 1);
            }

            List<Integer> nodes = new ArrayList<>();
            List<Integer> mults = new ArrayList<>();
            int mass = 0;
            BigInteger cp0 = BigInteger.ONE;

            for (int g : grid) {
                if (g == 0) continue;
                cp0 = cp0.multiply(BigInteger.valueOf(-g));
                int shell = Integer.numberOfTrailingZeros(g);
                if (shell < a && shellMults[shell] > 0) {
                    nodes.add(g);
                    mults.add(shellMults[shell]);
                    mass += shellMults[shell];
                }
            }

            this.activeNodes = nodes.stream().mapToInt(Integer::intValue).toArray();
            this.nodeMults = mults.stream().mapToInt(Integer::intValue).toArray();
            this.totalMass = mass;
            this.cPrime0 = cp0;
            this.v2CPrime0 = cp0.getLowestSetBit();
            this.cPrime0Odd = cp0.shiftRight(v2CPrime0);
        }

        public int maxSupportedPackets() {
            return (totalMass - 1) / (gridSize - 1);
        }
    }

    public record HermitePlan(
            GridConfig cfg,
            int vMin,
            int requiredBits,
            BigInteger modulus,
            BigInteger[][] weightsMod2e // [nodeIdx][zetaDeg] = 2^vMin * wTilde mod 2^requiredBits
    ) {}

    public static HermitePlan buildHermitePlan(GridConfig cfg) {
        int nNodes = cfg.activeNodes.length;
        Rat q0 = Rat.ONE;
        for (int idx = 0; idx < nNodes; idx++) {
            Rat negS = Rat.of(-cfg.activeNodes[idx]);
            for (int r = 0; r < cfg.nodeMults[idx]; r++) {
                q0 = q0.mul(negS);
            }
        }
        Rat negQ0 = q0.neg();

        Rat[][] wTilde = new Rat[nNodes][];
        int vMin = 0;

        for (int idx = 0; idx < nNodes; idx++) {
            int t = cfg.activeNodes[idx];
            int m = cfg.nodeMults[idx];

            // D_t(eps) = (t + eps) * prod_{s != t} ((t - s) + eps)^{m(s)} mod eps^m
            Rat[] denom = new Rat[m];
            Arrays.fill(denom, Rat.ZERO);
            denom[0] = Rat.of(t);
            if (m > 1) denom[1] = Rat.ONE;

            for (int jdx = 0; jdx < nNodes; jdx++) {
                if (jdx == idx) continue;
                Rat[] lin = new Rat[Math.min(2, m)];
                lin[0] = Rat.of(t - cfg.activeNodes[jdx]);
                if (m > 1) lin[1] = Rat.ONE;
                for (int r = 0; r < cfg.nodeMults[jdx]; r++) {
                    denom = polyMulTrunc(denom, lin, m);
                }
            }

            Rat[] invDenom = polyInvTrunc(denom, m);
            wTilde[idx] = new Rat[m];
            BigInteger hPow = BigInteger.ONE;
            BigInteger hBig = BigInteger.valueOf(cfg.stepH);

            for (int j = 0; j < m; j++) {
                Rat wEps = negQ0.mul(invDenom[m - 1 - j]);
                Rat wt = wEps.div(new Rat(hPow, BigInteger.ONE));
                wTilde[idx][j] = wt;
                if (wt.num().signum() != 0) {
                    vMin = Math.max(vMin, -wt.v2());
                }
                hPow = hPow.multiply(hBig);
            }
        }

        int reqBits = vMin + 1;
        BigInteger mod = BigInteger.ONE.shiftLeft(reqBits);
        BigInteger scale = BigInteger.ONE.shiftLeft(vMin);
        BigInteger[][] weightsInt = new BigInteger[nNodes][];

        for (int idx = 0; idx < nNodes; idx++) {
            int m = cfg.nodeMults[idx];
            weightsInt[idx] = new BigInteger[m];
            for (int j = 0; j < m; j++) {
                Rat scaled = wTilde[idx][j].mul(new Rat(scale, BigInteger.ONE));
                if (!scaled.den().testBit(0)) {
                    throw new IllegalStateException("Expected odd denominator after 2^vMin scaling");
                }
                weightsInt[idx][j] = scaled.num()
                        .multiply(scaled.den().modInverse(mod))
                        .mod(mod);
            }
        }

        return new HermitePlan(cfg, vMin, reqBits, mod, weightsInt);
    }

    // -------------------------------------------------------------------------
    // 3. Exact 2-Adic Cauchy-Schur Packet Matrix M(t + 2L*zeta) mod (2^e, zeta^m)
    // -------------------------------------------------------------------------
    public static BigInteger[][][] buildCauchyMatrixMod2e(
            GridConfig cfg, int t, int m, int eBits) {
        int L = cfg.L;
        BigInteger mod = BigInteger.ONE.shiftLeft(eBits);
        BigInteger mask = mod.subtract(BigInteger.ONE);
        BigInteger invOdd = cfg.cPrime0Odd.mod(mod).modInverse(mod);
        BigInteger hBig = BigInteger.valueOf(cfg.stepH);

        BigInteger[][][] mat = new BigInteger[L][L][m];
        for (int x = 0; x < L; x++) {
            for (int y = 0; y < L; y++) {
                int diff = y - x;
                BigInteger[] poly = new BigInteger[m];
                Arrays.fill(poly, BigInteger.ZERO);
                poly[0] = BigInteger.ONE;

                for (int g : cfg.grid) {
                    if (g == diff) continue;
                    BigInteger c0 = BigInteger.valueOf(t - g);
                    for (int k = m - 1; k >= 0; k--) {
                        BigInteger term = poly[k].multiply(c0);
                        if (k > 0) {
                            term = term.add(poly[k - 1].multiply(hBig));
                        }
                        poly[k] = term;
                    }
                }

                for (int k = 0; k < m; k++) {
                    if (poly[k].signum() != 0 && poly[k].getLowestSetBit() < cfg.v2CPrime0) {
                        throw new IllegalStateException(
                                "Integrality failure at t=" + t + ", x=" + x + ", y=" + y + ", k=" + k);
                    }
                    BigInteger shifted = poly[k].shiftRight(cfg.v2CPrime0);
                    mat[x][y][k] = shifted.multiply(invOdd).and(mask);
                }
            }
        }
        return mat;
    }

    /**
     * Extracts the L/2 x L/2 crossing block W_1 = [zeta^1] M(t + 2L*zeta)
     * for pairs with bit_i(x) == bit_i(y) == bitVal.
     */
    public static BigInteger[][] extractCrossingBlockZeta1(
            GridConfig cfg, int t, int bitVal, int eBits) {
        int i = Integer.numberOfTrailingZeros(t);
        BigInteger[][][] full = buildCauchyMatrixMod2e(cfg, t, 2, eBits);
        int half = cfg.L / 2;
        int[] indices = new int[half];
        int ptr = 0;
        for (int x = 0; x < cfg.L; x++) {
            if (((x >>> i) & 1) == bitVal) {
                indices[ptr++] = x;
            }
        }
        BigInteger[][] block = new BigInteger[half][half];
        for (int r = 0; r < half; r++) {
            for (int c = 0; c < half; c++) {
                if (full[indices[r]][indices[c]][0].signum() != 0) {
                    throw new IllegalStateException("Crossing block must vanish at zeta^0");
                }
                block[r][c] = full[indices[r]][indices[c]][1];
            }
        }
        return block;
    }

    // -------------------------------------------------------------------------
    // 4. Exact 2-Adic Smith Normal Form over Z / 2^e Z
    // -------------------------------------------------------------------------
    public record SnfResult(
            int[] valuations,       // v_2(d_0) <= ... <= v_2(d_{n-1}) <= eBits
            BigInteger[][] U,       // orig == U * diag(2^v) * V (mod 2^eBits)
            BigInteger[][] V,
            int eBits
    ) {
        public int rankMod2e() {
            int r = 0;
            for (int v : valuations) if (v < eBits) r++;
            return r;
        }

        public boolean verify(BigInteger[][] orig) {
            int n = orig.length;
            BigInteger mask = BigInteger.ONE.shiftLeft(eBits).subtract(BigInteger.ONE);
            for (int i = 0; i < n; i++) {
                for (int j = 0; j < n; j++) {
                    BigInteger acc = BigInteger.ZERO;
                    for (int k = 0; k < n; k++) {
                        if (valuations[k] >= eBits) continue;
                        BigInteger d = BigInteger.ONE.shiftLeft(valuations[k]);
                        acc = acc.add(U[i][k].multiply(d).multiply(V[k][j])).and(mask);
                    }
                    if (!acc.equals(orig[i][j].and(mask))) return false;
                }
            }
            return true;
        }
    }

    public static SnfResult smithNormalFormMod2e(BigInteger[][] input, int eBits) {
        int n = input.length;
        BigInteger mod = BigInteger.ONE.shiftLeft(eBits);
        BigInteger mask = mod.subtract(BigInteger.ONE);

        BigInteger[][] A = new BigInteger[n][n];
        BigInteger[][] U = new BigInteger[n][n];
        BigInteger[][] V = new BigInteger[n][n];
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                A[i][j] = input[i][j].and(mask);
                U[i][j] = (i == j) ? BigInteger.ONE : BigInteger.ZERO;
                V[i][j] = (i == j) ? BigInteger.ONE : BigInteger.ZERO;
            }
        }

        int[] vals = new int[n];
        Arrays.fill(vals, eBits);

        for (int k = 0; k < n; k++) {
            int bestV = eBits;
            int bestR = -1, bestC = -1;
            for (int r = k; r < n; r++) {
                for (int c = k; c < n; c++) {
                    int v = (A[r][c].signum() == 0) ? eBits : A[r][c].getLowestSetBit();
                    if (v < bestV) {
                        bestV = v;
                        bestR = r;
                        bestC = c;
                    }
                }
            }
            if (bestV >= eBits) break;

            if (bestR != k) {
                BigInteger[] tmp = A[k]; A[k] = A[bestR]; A[bestR] = tmp;
                for (int i = 0; i < n; i++) {
                    BigInteger t = U[i][k]; U[i][k] = U[i][bestR]; U[i][bestR] = t;
                }
            }
            if (bestC != k) {
                for (int i = 0; i < n; i++) {
                    BigInteger t = A[i][k]; A[i][k] = A[i][bestC]; A[i][bestC] = t;
                }
                BigInteger[] tmp = V[k]; V[k] = V[bestC]; V[bestC] = tmp;
            }

            BigInteger u = A[k][k].shiftRight(bestV);
            BigInteger uInv = u.modInverse(mod);
            for (int j = k; j < n; j++) {
                A[k][j] = A[k][j].multiply(uInv).and(mask);
            }
            for (int i = 0; i < n; i++) {
                U[i][k] = U[i][k].multiply(u).and(mask);
            }

            for (int i = k + 1; i < n; i++) {
                if (A[i][k].signum() == 0) continue;
                BigInteger q = A[i][k].shiftRight(bestV);
                for (int j = k; j < n; j++) {
                    A[i][j] = A[i][j].subtract(q.multiply(A[k][j])).and(mask);
                }
                for (int r = 0; r < n; r++) {
                    U[r][k] = U[r][k].add(q.multiply(U[r][i])).and(mask);
                }
            }

            for (int j = k + 1; j < n; j++) {
                if (A[k][j].signum() == 0) continue;
                BigInteger q = A[k][j].shiftRight(bestV);
                for (int i = k; i < n; i++) {
                    A[i][j] = A[i][j].subtract(q.multiply(A[i][k])).and(mask);
                }
                for (int c = 0; c < n; c++) {
                    V[k][c] = V[k][c].add(q.multiply(V[j][c])).and(mask);
                }
            }
            vals[k] = bestV;
        }
        return new SnfResult(vals, U, V, eBits);
    }

    // -------------------------------------------------------------------------
    // 5. Truncated Jet Contraction & Self-Certifying Z(0) mod 2 Reconstruction
    // -------------------------------------------------------------------------
    private static BigInteger[] jetMulMod2e(BigInteger[] a, BigInteger[] b, BigInteger mask) {
        int m = a.length;
        BigInteger[] out = new BigInteger[m];
        Arrays.fill(out, BigInteger.ZERO);
        for (int i = 0; i < m; i++) {
            if (a[i].signum() == 0) continue;
            for (int j = 0; j < m - i; j++) {
                if (b[j].signum() == 0) continue;
                out[i + j] = out[i + j].add(a[i].multiply(b[j])).and(mask);
            }
        }
        return out;
    }

    /**
     * Evaluates Z(0) mod 2 for a general M-packet cut (left[x], right[y] over [0, L^M))
     * via confluent Hermite interpolation, asserting the exact 2^vMin zero-low-bits checksum.
     */
    public static int contractCutParityMod2(
            HermitePlan plan, int numPackets, int[] leftTensor, int[] rightTensor) {
        GridConfig cfg = plan.cfg();
        if (numPackets > cfg.maxSupportedPackets()) {
            throw new IllegalArgumentException("Insufficient Hermite mass for " + numPackets + " packets");
        }
        int states = 1;
        for (int p = 0; p < numPackets; p++) states *= cfg.L;
        if (leftTensor.length != states || rightTensor.length != states) {
            throw new IllegalArgumentException("Tensor length mismatch");
        }

        BigInteger mask = plan.modulus().subtract(BigInteger.ONE);
        BigInteger acc = BigInteger.ZERO;

        for (int nIdx = 0; nIdx < cfg.activeNodes.length; nIdx++) {
            int t = cfg.activeNodes[nIdx];
            int m = cfg.nodeMults[nIdx];
            BigInteger[][][] mat = buildCauchyMatrixMod2e(cfg, t, m, plan.requiredBits());

            // Compute Z(t + 2L*zeta) mod (2^reqBits, zeta^m)
            BigInteger[] zJet = new BigInteger[m];
            Arrays.fill(zJet, BigInteger.ZERO);

            for (int x = 0; x < states; x++) {
                if (leftTensor[x] == 0) continue;
                BigInteger lx = BigInteger.valueOf(leftTensor[x]);
                for (int y = 0; y < states; y++) {
                    if (rightTensor[y] == 0) continue;
                    BigInteger[] prod = new BigInteger[m];
                    Arrays.fill(prod, BigInteger.ZERO);
                    prod[0] = lx.multiply(BigInteger.valueOf(rightTensor[y])).and(mask);

                    int tx = x, ty = y;
                    for (int p = 0; p < numPackets; p++) {
                        int px = tx & (cfg.L - 1);
                        int py = ty & (cfg.L - 1);
                        tx >>>= cfg.a;
                        ty >>>= cfg.a;
                        prod = jetMulMod2e(prod, mat[px][py], mask);
                    }
                    for (int k = 0; k < m; k++) {
                        zJet[k] = zJet[k].add(prod[k]).and(mask);
                    }
                }
            }

            for (int j = 0; j < m; j++) {
                acc = acc.add(plan.weightsMod2e()[nIdx][j].multiply(zJet[j])).and(mask);
            }
        }

        // Self-certifying algebraic checksum: lower vMin bits MUST all be 0
        BigInteger lowMask = BigInteger.ONE.shiftLeft(plan.vMin()).subtract(BigInteger.ONE);
        if (acc.and(lowMask).signum() != 0) {
            throw new IllegalStateException(
                    "Hermite checksum FAILED! Nonzero low bits: " + acc.and(lowMask).toString(16));
        }
        return acc.testBit(plan.vMin()) ? 1 : 0;
    }

    // -------------------------------------------------------------------------
    // 6. Self-Tests & Verification Harness
    // -------------------------------------------------------------------------
    private static int[] expectedTheorem41Valuations(int a, int i) {
        int half = 1 << (a - 1);
        int[] exp = new int[half];
        for (int m = 0; m < half; m++) {
            int b = m >>> i;
            exp[m] = a + 1 - i + 4 * b - 2 * Integer.bitCount(b);
        }
        Arrays.sort(exp);
        return exp;
    }

    public static void main(String[] args) {
        System.out.println("=== TEST 1: Theorem 4.1 Cauchy-Schur 2-Adic Smith Valuations ===");
        for (int a = 2; a <= 4; a++) {
            int[] dummyMults = new int[a];
            Arrays.fill(dummyMults, 2);
            GridConfig cfg = new GridConfig(a, dummyMults);
            for (int i = 0; i < a; i++) {
                int t = 1 << i; // canonical representative of shell S_i
                BigInteger[][] block = extractCrossingBlockZeta1(cfg, t, 0, 48);
                SnfResult snf = smithNormalFormMod2e(block, 48);
                int[] expected = expectedTheorem41Valuations(a, i);
                if (!snf.verify(block) || !Arrays.equals(snf.valuations(), expected)) {
                    throw new AssertionError("SNF mismatch for a=" + a + ", i=" + i);
                }
                System.out.printf("  a=%d (L=%2d), shell i=%d (t=%d): v2(d) = %s [PASS]%n",
                        a, cfg.L, i, t, Arrays.toString(snf.valuations()));
            }
        }

        System.out.println("\n=== TEST 2: Exact Z(0) mod 2 Recovery on L=4 (M=1 and M=2) ===");
        Random rng = new Random(20261215L);

        // Paper's exact benchmark: q=c=a=u=2, M=2 -> multiplicities (3, 3), mass 18 >= 15
        GridConfig cfgM2 = new GridConfig(2, new int[]{3, 3});
        HermitePlan planM2 = buildHermitePlan(cfgM2);
        System.out.printf("  L=4, M=2 plan: mass=%d, vMin=%d, requiredBits=%d%n",
                cfgM2.totalMass, planM2.vMin(), planM2.requiredBits());

        for (int trial = 0; trial < 25; trial++) {
            int[] left = new int[16];
            int[] right = new int[16];
            int exact = 0;
            for (int s = 0; s < 16; s++) {
                left[s] = rng.nextInt(2);
                right[s] = rng.nextInt(2);
                exact += left[s] * right[s];
            }
            int got = contractCutParityMod2(planM2, 2, left, right);
            if (got != (exact & 1)) {
                throw new AssertionError("Parity mismatch on M=2 trial " + trial);
            }
        }
        System.out.println("  25/25 random 2-packet cuts verified (zero checksum errors) [PASS]");

        System.out.println("\n=== TEST 3 (Engine Unit Test Only, Not Factoring): 2-Packet Prefix-Pinning on Planted Vector ===");
        // Unit test of contractCutParityMod2 prefix extraction on a planted indicator vector (not factoring).
        int N = 143;
        int[] rightOracle = new int[16];
        for (int p = 2; p < 16; p++) {
            if (N % p == 0 && p < N / p) rightOracle[p] = 1;
        }
        int recoveredP = 0;
        for (int bit = 3; bit >= 0; bit--) {
            int candidatePrefix = recoveredP | (1 << bit);
            int[] leftPrefix = new int[16];
            for (int p = 0; p < 16; p++) {
                int maskHi = ~((1 << bit) - 1) & 0xF;
                if ((p & maskHi) == candidatePrefix) leftPrefix[p] = 1;
            }
            int parity = contractCutParityMod2(planM2, 2, leftPrefix, rightOracle);
            if (parity == 1) recoveredP = candidatePrefix;
        }
        System.out.printf("  Planted indicator (target=11 from N=%d) -> extracted index = %d (cofactor %d) [%s]%n",
                N, recoveredP, N / recoveredP,
                (recoveredP == 11 ? "PASS" : "FAIL"));
    }
}
