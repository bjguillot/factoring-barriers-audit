import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.List;
import java.util.Random;

/**
 * MultiplierRankAudit (JDK 21+, tested on JDK 27)
 *
 * Day 3 falsification microscope comparing honest gate-level Schoolbook and
 * RNS-CRT multiplication cuts against support-matched random cuts under
 * 2-adic Cauchy-Schur deformation:
 *   Audit 1: Hermite taper sweep (vMin / requiredBits vs. generic Smith rank)
 *   Audit 2: Exact Z[T] degree deg(Z) and 2-adic jet valuation surplus
 *   Audit 3: Verified rectangular 2-adic SNF of [zeta^M](M(t+h*zeta)^otimes M)
 *            restricted to reachable cut supports (S_L x S_R) vs. random cuts
 *   Audit 4: Packet wire-ordering permutation sensitivity
 */
public final class MultiplierRankAudit {

    // -------------------------------------------------------------------------
    // 1. Exact Rectangular 2-Adic Smith Normal Form over Z / 2^e Z
    // -------------------------------------------------------------------------
    public record RectSnf(int rows, int cols, int[] valuations, int eBits) {
        public int rankMod2e() {
            int r = 0;
            for (int v : valuations) if (v < eBits) r++;
            return r;
        }
    }

    public static RectSnf smithNormalFormRectMod2e(
            BigInteger[][] input, int eBits, boolean verifyResult) {
        int R = input.length;
        int C = (R == 0) ? 0 : input[0].length;
        int d = Math.min(R, C);
        if (d == 0) return new RectSnf(R, C, new int[0], eBits);

        BigInteger mod = BigInteger.ONE.shiftLeft(eBits);
        BigInteger mask = mod.subtract(BigInteger.ONE);

        BigInteger[][] A = new BigInteger[R][C];
        for (int i = 0; i < R; i++) {
            for (int j = 0; j < C; j++) {
                A[i][j] = input[i][j].and(mask);
            }
        }

        BigInteger[][] U = verifyResult ? new BigInteger[R][R] : null;
        BigInteger[][] V = verifyResult ? new BigInteger[C][C] : null;
        if (verifyResult) {
            for (int i = 0; i < R; i++) {
                Arrays.fill(U[i], BigInteger.ZERO);
                U[i][i] = BigInteger.ONE;
            }
            for (int j = 0; j < C; j++) {
                Arrays.fill(V[j], BigInteger.ZERO);
                V[j][j] = BigInteger.ONE;
            }
        }

        int[] vals = new int[d];
        Arrays.fill(vals, eBits);

        for (int k = 0; k < d; k++) {
            int bestV = eBits;
            int bestR = -1, bestC = -1;
            for (int r = k; r < R; r++) {
                for (int c = k; c < C; c++) {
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
                if (verifyResult) {
                    for (int i = 0; i < R; i++) {
                        BigInteger t = U[i][k]; U[i][k] = U[i][bestR]; U[i][bestR] = t;
                    }
                }
            }
            if (bestC != k) {
                for (int i = 0; i < R; i++) {
                    BigInteger t = A[i][k]; A[i][k] = A[i][bestC]; A[i][bestC] = t;
                }
                if (verifyResult) {
                    BigInteger[] tmp = V[k]; V[k] = V[bestC]; V[bestC] = tmp;
                }
            }

            BigInteger u = A[k][k].shiftRight(bestV);
            BigInteger uInv = u.modInverse(mod);
            for (int j = k; j < C; j++) {
                A[k][j] = A[k][j].multiply(uInv).and(mask);
            }
            if (verifyResult) {
                for (int i = 0; i < R; i++) {
                    U[i][k] = U[i][k].multiply(u).and(mask);
                }
            }

            for (int i = k + 1; i < R; i++) {
                if (A[i][k].signum() == 0) continue;
                BigInteger q = A[i][k].shiftRight(bestV);
                for (int j = k; j < C; j++) {
                    A[i][j] = A[i][j].subtract(q.multiply(A[k][j])).and(mask);
                }
                if (verifyResult) {
                    for (int r = 0; r < R; r++) {
                        U[r][k] = U[r][k].add(q.multiply(U[r][i])).and(mask);
                    }
                }
            }

            for (int j = k + 1; j < C; j++) {
                if (A[k][j].signum() == 0) continue;
                BigInteger q = A[k][j].shiftRight(bestV);
                for (int i = k; i < R; i++) {
                    A[i][j] = A[i][j].subtract(q.multiply(A[i][k])).and(mask);
                }
                if (verifyResult) {
                    for (int c = 0; c < C; c++) {
                        V[k][c] = V[k][c].add(q.multiply(V[j][c])).and(mask);
                    }
                }
            }
            vals[k] = bestV;
        }

        if (verifyResult) {
            for (int i = 0; i < R; i++) {
                for (int j = 0; j < C; j++) {
                    BigInteger acc = BigInteger.ZERO;
                    for (int k = 0; k < d; k++) {
                        if (vals[k] >= eBits) continue;
                        BigInteger diag = BigInteger.ONE.shiftLeft(vals[k]);
                        acc = acc.add(U[i][k].multiply(diag).multiply(V[k][j])).and(mask);
                    }
                    if (!acc.equals(input[i][j].and(mask))) {
                        throw new AssertionError("Rectangular SNF verification failed at (" + i + "," + j + ")");
                    }
                }
            }
        }
        return new RectSnf(R, C, vals, eBits);
    }

    // -------------------------------------------------------------------------
    // 2. Interior Multi-Block Gate Projection
    // -------------------------------------------------------------------------
    public record CutSupports(
            String label,
            int cutWidth,
            int[] cutWires,
            int[] leftTensor,
            int[] rightTensor,
            int[] leftSupport,
            int[] rightSupport
    ) {}

    private static int[] extractSupport(int[] tensor) {
        List<Integer> s = new ArrayList<>();
        for (int i = 0; i < tensor.length; i++) {
            if (tensor[i] != 0) s.add(i);
        }
        return s.stream().mapToInt(Integer::intValue).toArray();
    }

    public static CutSupports extractBlockCut(
            String label,
            MulBtnCompiler.BtnGraph g,
            boolean[] leftMask,
            boolean[] rightMask) {
        int nW = g.numWires();
        BitSet touchL = new BitSet(nW);
        BitSet touchR = new BitSet(nW);
        for (int gi = 0; gi < g.gates.size(); gi++) {
            MulBtnCompiler.Gate gate = g.gates.get(gi);
            if (leftMask[gi]) {
                for (int w : gate.inWires()) touchL.set(w);
                for (int w : gate.outWires()) touchL.set(w);
            }
            if (rightMask[gi]) {
                for (int w : gate.inWires()) touchR.set(w);
                for (int w : gate.outWires()) touchR.set(w);
            }
        }

        List<Integer> cutList = new ArrayList<>();
        for (int w = 0; w < nW; w++) {
            if (w == g.const0Wire || w == g.const1Wire) continue;
            if (touchL.get(w) && touchR.get(w)) cutList.add(w);
        }
        int[] cutWires = cutList.stream().mapToInt(Integer::intValue).toArray();

        int[] leftT = projectGateSubset(g, leftMask, cutWires);
        int[] rightT = projectGateSubset(g, rightMask, cutWires);
        return new CutSupports(label, cutWires.length, cutWires,
                leftT, rightT, extractSupport(leftT), extractSupport(rightT));
    }

    private static int[] projectGateSubset(
            MulBtnCompiler.BtnGraph g, boolean[] blockMask, int[] cutWires) {
        int nW = g.numWires();
        int cw = cutWires.length;
        BitSet touched = new BitSet(nW);
        boolean[] driven = new boolean[nW];
        for (int gi = 0; gi < g.gates.size(); gi++) {
            if (!blockMask[gi]) continue;
            MulBtnCompiler.Gate gate = g.gates.get(gi);
            for (int w : gate.inWires()) touched.set(w);
            for (int w : gate.outWires()) {
                touched.set(w);
                driven[w] = true;
            }
        }

        int[] cutPos = new int[nW];
        Arrays.fill(cutPos, -1);
        for (int b = 0; b < cw; b++) cutPos[cutWires[b]] = b;

        List<Integer> localFreeList = new ArrayList<>();
        for (int w : g.freePrimary) {
            if (touched.get(w) && cutPos[w] == -1) localFreeList.add(w);
        }
        int[] localFree = localFreeList.stream().mapToInt(Integer::intValue).toArray();

        int[] tensor = new int[1 << cw];
        int[] w = new int[nW];

        for (int cutState = 0; cutState < (1 << cw); cutState++) {
            int count = 0;
            for (int lMask = 0; lMask < (1 << localFree.length); lMask++) {
                Arrays.fill(w, -1);
                w[g.const0Wire] = 0;
                w[g.const1Wire] = 1;
                for (int b = 0; b < cw; b++) {
                    int wid = cutWires[b];
                    if (!driven[wid]) w[wid] = (cutState >>> b) & 1;
                }
                for (int i = 0; i < localFree.length; i++) {
                    w[localFree[i]] = (lMask >>> i) & 1;
                }

                boolean ok = true;
                for (int gi = 0; ok && gi < g.gates.size(); gi++) {
                    if (!blockMask[gi]) continue;
                    MulBtnCompiler.Gate gate = g.gates.get(gi);
                    int[] inVals = new int[gate.inWires().length];
                    for (int i = 0; i < inVals.length; i++) {
                        int v = w[gate.inWires()[i]];
                        if (v == -1) {
                            throw new IllegalStateException(
                                    "Missing input wire " + gate.inWires()[i] + " at gate " + gate.name());
                        }
                        inVals[i] = v;
                    }
                    int[] outVals = new int[gate.outWires().length];
                    if (!gate.fn().eval(inVals, outVals)) {
                        ok = false;
                        break;
                    }
                    for (int i = 0; i < outVals.length; i++) {
                        int wid = gate.outWires()[i];
                        int cp = cutPos[wid];
                        if (cp != -1 && outVals[i] != ((cutState >>> cp) & 1)) {
                            ok = false;
                            break;
                        }
                        w[wid] = outVals[i];
                    }
                }
                if (ok) count++;
            }
            tensor[cutState] = count;
        }
        return tensor;
    }

    // -------------------------------------------------------------------------
    // 3. Exact Z[T] Degree & Jet Valuation Helpers (Audit 2)
    // -------------------------------------------------------------------------
    private static BigInteger[] polyMul(BigInteger[] a, BigInteger[] b) {
        BigInteger[] out = new BigInteger[a.length + b.length - 1];
        Arrays.fill(out, BigInteger.ZERO);
        for (int i = 0; i < a.length; i++) {
            if (a[i].signum() == 0) continue;
            for (int j = 0; j < b.length; j++) {
                if (b[j].signum() == 0) continue;
                out[i + j] = out[i + j].add(a[i].multiply(b[j]));
            }
        }
        return out;
    }

    private static int exactDeformedDegree(
            CauchyHermiteCore.GridConfig cfg, int numPackets,
            int[] leftTensor, int[] rightTensor) {
        int L = cfg.L;
        int deg1 = cfg.gridSize - 1;
        BigInteger[][] basePolys = new BigInteger[2 * L - 1][];
        for (int diff = -(L - 1); diff <= L - 1; diff++) {
            BigInteger[] p = new BigInteger[]{BigInteger.ONE};
            for (int g : cfg.grid) {
                if (g == diff) continue;
                p = polyMul(p, new BigInteger[]{BigInteger.valueOf(-g), BigInteger.ONE});
            }
            basePolys[diff + (L - 1)] = p;
        }

        int maxDeg = numPackets * deg1;
        BigInteger[] zPoly = new BigInteger[maxDeg + 1];
        Arrays.fill(zPoly, BigInteger.ZERO);

        int[] suppL = extractSupport(leftTensor);
        int[] suppR = extractSupport(rightTensor);
        long exactDot = 0;

        for (int x : suppL) {
            BigInteger lx = BigInteger.valueOf(leftTensor[x]);
            for (int y : suppR) {
                if (x == y) exactDot += (long) leftTensor[x] * rightTensor[y];
                BigInteger[] term = new BigInteger[]{lx.multiply(BigInteger.valueOf(rightTensor[y]))};
                int tx = x, ty = y;
                for (int p = 0; p < numPackets; p++) {
                    int px = tx & (L - 1);
                    int py = ty & (L - 1);
                    tx >>>= cfg.a;
                    ty >>>= cfg.a;
                    term = polyMul(term, basePolys[(py - px) + (L - 1)]);
                }
                for (int k = 0; k < term.length; k++) {
                    zPoly[k] = zPoly[k].add(term[k]);
                }
            }
        }

        // Exactness sanity check: zPoly(0) == C'(0)^M * exactDot
        BigInteger expected0 = cfg.cPrime0.pow(numPackets).multiply(BigInteger.valueOf(exactDot));
        if (!zPoly[0].equals(expected0)) {
            throw new AssertionError("Exact Z[T] constant-term mismatch!");
        }

        for (int d = maxDeg; d >= 0; d--) {
            if (zPoly[d].signum() != 0) return d;
        }
        return -1;
    }

    private static int minJetValuation(
            CauchyHermiteCore.HermitePlan plan, int numPackets,
            int[] leftTensor, int[] rightTensor) {
        CauchyHermiteCore.GridConfig cfg = plan.cfg();
        BigInteger mask = plan.modulus().subtract(BigInteger.ONE);
        int[] suppL = extractSupport(leftTensor);
        int[] suppR = extractSupport(rightTensor);
        int minV = plan.requiredBits();

        for (int nIdx = 0; nIdx < cfg.activeNodes.length; nIdx++) {
            int t = cfg.activeNodes[nIdx];
            int m = cfg.nodeMults[nIdx];
            BigInteger[][][] mat = CauchyHermiteCore.buildCauchyMatrixMod2e(cfg, t, m, plan.requiredBits());
            BigInteger[] zJet = new BigInteger[m];
            Arrays.fill(zJet, BigInteger.ZERO);

            for (int x : suppL) {
                BigInteger lx = BigInteger.valueOf(leftTensor[x]);
                for (int y : suppR) {
                    BigInteger[] prod = new BigInteger[m];
                    Arrays.fill(prod, BigInteger.ZERO);
                    prod[0] = lx.multiply(BigInteger.valueOf(rightTensor[y])).and(mask);
                    int tx = x, ty = y;
                    for (int p = 0; p < numPackets; p++) {
                        int px = tx & (cfg.L - 1);
                        int py = ty & (cfg.L - 1);
                        tx >>>= cfg.a;
                        ty >>>= cfg.a;
                        BigInteger[] next = new BigInteger[m];
                        Arrays.fill(next, BigInteger.ZERO);
                        for (int i = 0; i < m; i++) {
                            if (prod[i].signum() == 0) continue;
                            for (int j = 0; j < m - i; j++) {
                                if (mat[px][py][j].signum() == 0) continue;
                                next[i + j] = next[i + j].add(prod[i].multiply(mat[px][py][j])).and(mask);
                            }
                        }
                        prod = next;
                    }
                    for (int k = 0; k < m; k++) {
                        zJet[k] = zJet[k].add(prod[k]).and(mask);
                    }
                }
            }
            for (int k = 0; k < m; k++) {
                if (zJet[k].signum() != 0) {
                    minV = Math.min(minV, zJet[k].getLowestSetBit());
                }
            }
        }
        return minV;
    }

    // -------------------------------------------------------------------------
    // 4. Support-Restricted Order-M Crossing Operator Builder (Audits 3 & 4)
    // -------------------------------------------------------------------------
    private static BigInteger[][] buildRestrictedJetMatrix(
            CauchyHermiteCore.GridConfig cfg, int numPackets, int t, int orderK,
            int eBits, int[] suppL, int[] suppR) {
        int L = cfg.L;
        int m = orderK + 1;
        BigInteger mask = BigInteger.ONE.shiftLeft(eBits).subtract(BigInteger.ONE);
        BigInteger[][][] mat = CauchyHermiteCore.buildCauchyMatrixMod2e(cfg, t, m, eBits);

        BigInteger[][] out = new BigInteger[suppL.length][suppR.length];
        BigInteger[] prod = new BigInteger[m];
        BigInteger[] next = new BigInteger[m];

        for (int r = 0; r < suppL.length; r++) {
            int x = suppL[r];
            for (int c = 0; c < suppR.length; c++) {
                int y = suppR[c];
                Arrays.fill(prod, BigInteger.ZERO);
                prod[0] = BigInteger.ONE;
                int tx = x, ty = y;
                for (int p = 0; p < numPackets; p++) {
                    int px = tx & (L - 1);
                    int py = ty & (L - 1);
                    tx >>>= cfg.a;
                    ty >>>= cfg.a;
                    Arrays.fill(next, BigInteger.ZERO);
                    for (int i = 0; i < m; i++) {
                        if (prod[i].signum() == 0) continue;
                        for (int j = 0; j < m - i; j++) {
                            if (mat[px][py][j].signum() == 0) continue;
                            next[i + j] = next[i + j].add(prod[i].multiply(mat[px][py][j])).and(mask);
                        }
                    }
                    BigInteger[] swap = prod; prod = next; next = swap;
                }
                out[r][c] = prod[orderK];
            }
        }
        return out;
    }

    private static int[] randomSubset(Random rng, int domainSize, int count) {
        int[] pool = new int[domainSize];
        for (int i = 0; i < domainSize; i++) pool[i] = i;
        for (int i = 0; i < count; i++) {
            int j = i + rng.nextInt(domainSize - i);
            int tmp = pool[i]; pool[i] = pool[j]; pool[j] = tmp;
        }
        int[] res = Arrays.copyOf(pool, count);
        Arrays.sort(res);
        return res;
    }

    private static int[] permuteSupport(int[] supp, int[] bitPerm) {
        int[] out = new int[supp.length];
        for (int idx = 0; idx < supp.length; idx++) {
            int x = supp[idx];
            int y = 0;
            for (int newPos = 0; newPos < bitPerm.length; newPos++) {
                if (((x >>> bitPerm[newPos]) & 1) != 0) {
                    y |= (1 << newPos);
                }
            }
            out[idx] = y;
        }
        Arrays.sort(out);
        return out;
    }

    private static void runRankComparison(
            String name, int a, int numPackets, int[] suppL, int[] suppR,
            int t, int[] eLevels, int randTrials, Random rng) {
        int[] dummy = new int[a];
        Arrays.fill(dummy, 1);
        CauchyHermiteCore.GridConfig cfg = new CauchyHermiteCore.GridConfig(a, dummy);
        int domain = 1 << (a * numPackets);
        int shell = Integer.numberOfTrailingZeros(t);

        // Generic single-packet crossing rank for reference
        BigInteger[][] singleBlock = CauchyHermiteCore.extractCrossingBlockZeta1(cfg, t, 0, 48);
        CauchyHermiteCore.SnfResult singleSnf = CauchyHermiteCore.smithNormalFormMod2e(singleBlock, 48);

        System.out.printf("%n  [%s] a=%d (L=%d), M=%d, t=%d (shell i=%d), |S_L|=%d, |S_R|=%d (min=%d)%n",
                name, a, cfg.L, numPackets, t, shell, suppL.length, suppR.length,
                Math.min(suppL.length, suppR.length));

        for (int e : eLevels) {
            BigInteger[][] mulMat = buildRestrictedJetMatrix(cfg, numPackets, t, numPackets, e, suppL, suppR);
            RectSnf mulSnf = smithNormalFormRectMod2e(mulMat, e, true);

            int sumRand = 0, minRand = Integer.MAX_VALUE, maxRand = 0;
            for (int tr = 0; tr < randTrials; tr++) {
                int[] rL = randomSubset(rng, domain, suppL.length);
                int[] rR = randomSubset(rng, domain, suppR.length);
                BigInteger[][] rMat = buildRestrictedJetMatrix(cfg, numPackets, t, numPackets, e, rL, rR);
                int rRank = smithNormalFormRectMod2e(rMat, e, false).rankMod2e();
                sumRand += rRank;
                minRand = Math.min(minRand, rRank);
                maxRand = Math.max(maxRand, rRank);
            }

            int singleRankAtE = 0;
            for (int v : singleSnf.valuations()) if (v < e) singleRankAtE++;
            int genericBound = 1;
            for (int p = 0; p < numPackets; p++) genericBound *= singleRankAtE;

            int show = Math.min(8, mulSnf.valuations().length);
            int[] topVals = Arrays.copyOf(mulSnf.valuations(), show);
            System.out.printf("    mod 2^%2d: MUL rank = %2d | RAND avg = %5.2f [%2d..%2d] | generic W1^M bound = %3d | first v2 = %s%n",
                    e, mulSnf.rankMod2e(), (double) sumRand / randTrials, minRand, maxRand,
                    genericBound, Arrays.toString(topVals));
        }
    }

    // -------------------------------------------------------------------------
    // 5. Main Execution Suite
    // -------------------------------------------------------------------------
    public static void main(String[] args) {
        Random rng = new Random(20261215L);

        System.out.println("=== AUDIT 1: Hermite Taper Sweep (vMin / requiredBits vs. Shell-0 Rank) ===");
        int[][] tapersA3 = {
                {3, 2, 0}, {3, 1, 2}, {2, 3, 2}, {2, 2, 4}, {4, 0, 0}
        };
        System.out.println("  -- a=3 (L=8, M=2, need mass >= 31; shell-0 W1 vals = [4, 6, 10, 12]) --");
        for (int[] mults : tapersA3) {
            CauchyHermiteCore.GridConfig cfg = new CauchyHermiteCore.GridConfig(3, mults);
            if (cfg.maxSupportedPackets() < 2) continue;
            CauchyHermiteCore.HermitePlan plan = CauchyHermiteCore.buildHermitePlan(cfg);
            BigInteger[][] blk = CauchyHermiteCore.extractCrossingBlockZeta1(cfg, 1, 0, plan.requiredBits());
            int r0 = CauchyHermiteCore.smithNormalFormMod2e(blk, plan.requiredBits()).rankMod2e();
            System.out.printf("    mults=%-10s mass=%2d -> vMin=%2d, reqBits=%2d | shell-0 rank mod 2^req = %d/4%n",
                    Arrays.toString(mults), cfg.totalMass, plan.vMin(), plan.requiredBits(), r0);
        }

        int[][] tapersA4 = {
                {3, 2, 1, 0}, {2, 2, 2, 1}, {2, 2, 3, 2}, {3, 2, 0, 0}, {4, 0, 0, 0}
        };
        System.out.println("  -- a=4 (L=16, M=2, need mass >= 63; shell-0 W1 vals = [5,7,11,13,19,21,25,27]) --");
        for (int[] mults : tapersA4) {
            CauchyHermiteCore.GridConfig cfg = new CauchyHermiteCore.GridConfig(4, mults);
            if (cfg.maxSupportedPackets() < 2) continue;
            CauchyHermiteCore.HermitePlan plan = CauchyHermiteCore.buildHermitePlan(cfg);
            BigInteger[][] blk = CauchyHermiteCore.extractCrossingBlockZeta1(cfg, 1, 0, plan.requiredBits());
            int r0 = CauchyHermiteCore.smithNormalFormMod2e(blk, plan.requiredBits()).rankMod2e();
            System.out.printf("    mults=%-12s mass=%2d -> vMin=%2d, reqBits=%2d | shell-0 rank mod 2^req = %d/8%n",
                    Arrays.toString(mults), cfg.totalMass, plan.vMin(), plan.requiredBits(), r0);
        }

        System.out.println("\n=== AUDIT 2: Exact Z[T] Degree & Jet Valuation Surplus (k=5, a=3, M=2) ===");
        CauchyHermiteCore.HermitePlan planA3 =
                CauchyHermiteCore.buildHermitePlan(new CauchyHermiteCore.GridConfig(3, new int[]{2, 3, 2}));
        int maxDegA3 = 2 * (planA3.cfg().gridSize - 1);
        for (long N : new long[]{323, 667, 899}) {
            MulBtnCompiler.BtnGraph sb = MulBtnCompiler.compileSchoolbook(5, N);
            MulBtnCompiler.Bipartition sbCut = MulBtnCompiler.schoolbookBitSliceCut(sb, 2);
            int[] sbL = sbCut.projectSide(true, 6, 0, 0);
            int[] sbR = sbCut.projectSide(false, 6, 0, 0);
            int sbDeg = exactDeformedDegree(planA3.cfg(), 2, sbL, sbR);
            int sbMinV = minJetValuation(planA3, 2, sbL, sbR);

            MulBtnCompiler.BtnGraph rns = MulBtnCompiler.compileRnsCrt(5, N, new int[]{3, 5, 7, 11});
            MulBtnCompiler.Bipartition rnsCut = MulBtnCompiler.rnsChannelCut(rns, 2);
            int[] rnsL = rnsCut.projectSide(true, 6, 0, 0);
            int[] rnsR = rnsCut.projectSide(false, 6, 0, 0);
            int rnsDeg = exactDeformedDegree(planA3.cfg(), 2, rnsL, rnsR);
            int rnsMinV = minJetValuation(planA3, 2, rnsL, rnsR);

            System.out.printf("  N=%3d | Schoolbook(|L|=%2d,|R|=%2d): deg=%2d/%2d, minV2(zJet)=%2d | RNS(|L|=%2d,|R|=%2d): deg=%2d/%2d, minV2(zJet)=%2d%n",
                    N, extractSupport(sbL).length, extractSupport(sbR).length, sbDeg, maxDegA3, sbMinV,
                    extractSupport(rnsL).length, extractSupport(rnsR).length, rnsDeg, maxDegA3, rnsMinV);
        }

        System.out.println("\n=== AUDIT 3: Support-Restricted 2-Adic Smith Rank (MUL vs. Support-Matched RAND) ===");

        // Case 3A: RNS-CRT interior cut {5} | {7} on k=6 (N=2491=47x53), 8 cut wires -> a=4, M=2
        MulBtnCompiler.BtnGraph rns6 = MulBtnCompiler.compileRnsCrt(6, 2491, new int[]{5, 7, 11, 13});
        boolean[] rns6L = new boolean[rns6.gates.size()];
        boolean[] rns6R = new boolean[rns6.gates.size()];
        for (int i = 0; i < rns6.gates.size(); i++) {
            int tag = rns6.gates.get(i).groupTag();
            rns6L[i] = (tag == 0);
            rns6R[i] = (tag == 1);
        }
        CutSupports cutRns6 = extractBlockCut("RNS k=6 N=2491 {5}|{7}", rns6, rns6L, rns6R);
        runRankComparison(cutRns6.label(), 4, 2, cutRns6.leftSupport(), cutRns6.rightSupport(),
                1, new int[]{12, 16, 24, 32}, 20, rng);
        runRankComparison(cutRns6.label(), 4, 2, cutRns6.leftSupport(), cutRns6.rightSupport(),
                2, new int[]{8, 12, 16, 24}, 20, rng);

        // Case 3B: Schoolbook interior cut cols 0..3 | cols 4..6 on k=6 (N=2491), 9 cut wires -> a=3, M=3
        MulBtnCompiler.BtnGraph sb6 = MulBtnCompiler.compileSchoolbook(6, 2491);
        boolean[] sb6L = new boolean[sb6.gates.size()];
        boolean[] sb6R = new boolean[sb6.gates.size()];
        for (int i = 0; i < sb6.gates.size(); i++) {
            int tag = sb6.gates.get(i).groupTag();
            sb6L[i] = (tag >= 0 && tag <= 3);
            sb6R[i] = (tag >= 4 && tag <= 6);
        }
        CutSupports cutSb6 = extractBlockCut("Schoolbook k=6 N=2491 cols[0..3]|[4..6]", sb6, sb6L, sb6R);
        runRankComparison(cutSb6.label(), 3, 3, cutSb6.leftSupport(), cutSb6.rightSupport(),
                1, new int[]{12, 18, 24, 32}, 20, rng);

        // Case 3C: RNS-CRT interior cut {5,7} | {11,13} on k=7 (N=11413=101x113), 10 cut wires -> a=5, M=2
        MulBtnCompiler.BtnGraph rns7 = MulBtnCompiler.compileRnsCrt(7, 11413, new int[]{5, 7, 11, 13, 17});
        boolean[] rns7L = new boolean[rns7.gates.size()];
        boolean[] rns7R = new boolean[rns7.gates.size()];
        for (int i = 0; i < rns7.gates.size(); i++) {
            int tag = rns7.gates.get(i).groupTag();
            rns7L[i] = (tag == 0 || tag == 1);
            rns7R[i] = (tag == 2 || tag == 3);
        }
        CutSupports cutRns7 = extractBlockCut("RNS k=7 N=11413 {5,7}|{11,13}", rns7, rns7L, rns7R);
        runRankComparison(cutRns7.label(), 5, 2, cutRns7.leftSupport(), cutRns7.rightSupport(),
                1, new int[]{16, 24, 32, 48}, 20, rng);

        System.out.println("\n=== AUDIT 4: Wire-to-Packet Permutation Sensitivity (RNS k=6 {5}|{7}, a=4, M=2, t=1) ===");
        int[] naturalPerm = {0, 1, 2, 3, 4, 5, 6, 7};       // [p1,p2,p3,p4] | [q1,q2,q3,q4]
        int[] interleavedPerm = {0, 4, 1, 5, 2, 6, 3, 7};   // [p1,q1,p2,q2] | [p3,q3,p4,q4]
        int[] reversedPerm = {7, 6, 5, 4, 3, 2, 1, 0};      // MSB-first inside packets

        CauchyHermiteCore.GridConfig cfgA4 = new CauchyHermiteCore.GridConfig(4, new int[]{1, 1, 1, 1});
        int[][] namedPerms = {naturalPerm, interleavedPerm, reversedPerm};
        String[] permNames = {"Natural [p|q]", "Interleaved [p_i,q_i]", "Reversed [MSB-first]"};
        int[] auditE = {16, 24, 32};

        for (int pIdx = 0; pIdx < namedPerms.length; pIdx++) {
            int[] pL = permuteSupport(cutRns6.leftSupport(), namedPerms[pIdx]);
            int[] pR = permuteSupport(cutRns6.rightSupport(), namedPerms[pIdx]);
            StringBuilder sbOut = new StringBuilder();
            sbOut.append(String.format("  %-22s:", permNames[pIdx]));
            for (int e : auditE) {
                BigInteger[][] mat = buildRestrictedJetMatrix(cfgA4, 2, 1, 2, e, pL, pR);
                int rk = smithNormalFormRectMod2e(mat, e, true).rankMod2e();
                sbOut.append(String.format(" mod 2^%d -> rank=%2d |", e, rk));
            }
            System.out.println(sbOut);
        }

        // Compare against 10 random wire permutations
        for (int e : auditE) {
            int minRk = Integer.MAX_VALUE, maxRk = 0, sumRk = 0;
            for (int tr = 0; tr < 10; tr++) {
                int[] rp = randomSubset(rng, 8, 8); // sorted -> shuffle explicitly below
                for (int i = 0; i < 8; i++) {
                    int j = i + rng.nextInt(8 - i);
                    int tmp = rp[i]; rp[i] = rp[j]; rp[j] = tmp;
                }
                int[] pL = permuteSupport(cutRns6.leftSupport(), rp);
                int[] pR = permuteSupport(cutRns6.rightSupport(), rp);
                BigInteger[][] mat = buildRestrictedJetMatrix(cfgA4, 2, 1, 2, e, pL, pR);
                int rk = smithNormalFormRectMod2e(mat, e, false).rankMod2e();
                minRk = Math.min(minRk, rk);
                maxRk = Math.max(maxRk, rk);
                sumRk += rk;
            }
            System.out.printf("  Random wire perms (10) mod 2^%d: avg=%5.2f [%2d..%2d]%n",
                    e, sumRk / 10.0, minRk, maxRk);
        }
    }
}

