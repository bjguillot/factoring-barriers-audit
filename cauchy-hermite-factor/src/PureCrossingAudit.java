import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;

/**
 * PureCrossingAudit (JDK 21+, tested on JDK 27)
 *
 * Isolates the uncontaminated crossing operator W_1^{\otimes M} by restricting
 * supports to matching packet-bit signatures sigma_i(x) == sigma_i(y), where
 * P_0 = 0 identically on every packet. Compares exact 2-adic Smith ranks of
 * multiplication supports against support-matched same-sector random subsets
 * and the exact tensor-product bound #{(j_1,...,j_M) : sum v2(d_{j_p}) < e}.
 */
public final class PureCrossingAudit {

    private static int signature(int state, int a, int M, int bitI) {
        int sig = 0;
        for (int p = 0; p < M; p++) {
            int pkt = (state >>> (p * a)) & ((1 << a) - 1);
            sig |= (((pkt >>> bitI) & 1) << p);
        }
        return sig;
    }

    private static int[] filterBySignature(int[] supp, int a, int M, int bitI, int targetSig) {
        List<Integer> out = new ArrayList<>();
        for (int x : supp) {
            if (signature(x, a, M, bitI) == targetSig) out.add(x);
        }
        return out.stream().mapToInt(Integer::intValue).toArray();
    }

    private static int[] allInSector(int a, int M, int bitI, int targetSig) {
        int domain = 1 << (a * M);
        List<Integer> out = new ArrayList<>();
        for (int x = 0; x < domain; x++) {
            if (signature(x, a, M, bitI) == targetSig) out.add(x);
        }
        return out.stream().mapToInt(Integer::intValue).toArray();
    }

    private static int[] sampleFromPool(Random rng, int[] pool, int count) {
        int[] copy = pool.clone();
        for (int i = 0; i < count; i++) {
            int j = i + rng.nextInt(copy.length - i);
            int tmp = copy[i]; copy[i] = copy[j]; copy[j] = tmp;
        }
        int[] res = Arrays.copyOf(copy, count);
        Arrays.sort(res);
        return res;
    }

    private static BigInteger[][] buildPureW1TensorMatrix(
            CauchyHermiteCore.GridConfig cfg, int M, int t, int eBits,
            int[] suppL, int[] suppR) {
        int L = cfg.L;
        int bitI = Integer.numberOfTrailingZeros(t);
        BigInteger mask = BigInteger.ONE.shiftLeft(eBits).subtract(BigInteger.ONE);
        BigInteger[][][] mat = CauchyHermiteCore.buildCauchyMatrixMod2e(cfg, t, 2, eBits);

        BigInteger[][] out = new BigInteger[suppL.length][suppR.length];
        for (int r = 0; r < suppL.length; r++) {
            int x = suppL[r];
            for (int c = 0; c < suppR.length; c++) {
                int y = suppR[c];
                BigInteger prod = BigInteger.ONE;
                int tx = x, ty = y;
                for (int p = 0; p < M; p++) {
                    int px = tx & (L - 1);
                    int py = ty & (L - 1);
                    tx >>>= cfg.a;
                    ty >>>= cfg.a;
                    if (((px >>> bitI) & 1) != ((py >>> bitI) & 1)) {
                        throw new IllegalStateException("Non-crossing pair leaked into pure W1 audit");
                    }
                    if (mat[px][py][0].signum() != 0) {
                        throw new IllegalStateException("Non-zero zeta^0 term in crossing sector!");
                    }
                    prod = prod.multiply(mat[px][py][1]).and(mask);
                }
                out[r][c] = prod;
            }
        }
        return out;
    }

    private static int exactTensorRankBound(int[] singleVals, int M, int eBits) {
        if (M == 2) {
            int count = 0;
            for (int v1 : singleVals) {
                for (int v2 : singleVals) {
                    if (v1 + v2 < eBits) count++;
                }
            }
            return count;
        }
        throw new UnsupportedOperationException("M=" + M);
    }

    private static int[] permuteSupport(int[] supp, int[] bitPerm) {
        int[] out = new int[supp.length];
        for (int idx = 0; idx < supp.length; idx++) {
            int x = supp[idx];
            int y = 0;
            for (int newPos = 0; newPos < bitPerm.length; newPos++) {
                if (((x >>> bitPerm[newPos]) & 1) != 0) y |= (1 << newPos);
            }
            out[idx] = y;
        }
        Arrays.sort(out);
        return out;
    }

    private static void auditPureCrossing(
            String label, int a, int M, int t, int[] suppL, int[] suppR,
            int[] eLevels, int randTrials, Random rng) {
        int[] dummy = new int[a];
        Arrays.fill(dummy, 1);
        CauchyHermiteCore.GridConfig cfg = new CauchyHermiteCore.GridConfig(a, dummy);
        int bitI = Integer.numberOfTrailingZeros(t);

        BigInteger[][] singleBlk = CauchyHermiteCore.extractCrossingBlockZeta1(cfg, t, 0, 64);
        int[] singleVals = CauchyHermiteCore.smithNormalFormMod2e(singleBlk, 64).valuations();

        // Pick sector with largest min(|S_L|, |S_R|)
        int bestSig = 0, bestMin = -1;
        for (int sig = 0; sig < (1 << M); sig++) {
            int lSz = filterBySignature(suppL, a, M, bitI, sig).length;
            int rSz = filterBySignature(suppR, a, M, bitI, sig).length;
            if (Math.min(lSz, rSz) > bestMin) {
                bestMin = Math.min(lSz, rSz);
                bestSig = sig;
            }
        }

        int[] secL = filterBySignature(suppL, a, M, bitI, bestSig);
        int[] secR = filterBySignature(suppR, a, M, bitI, bestSig);
        int[] pool = allInSector(a, M, bitI, bestSig);

        System.out.printf("%n[%s] a=%d (L=%d), M=%d, t=%d (i=%d), sig=%d: |secL|=%d, |secR|=%d (pool=%d)%n",
                label, a, cfg.L, M, t, bitI, bestSig, secL.length, secR.length, pool.length);

        for (int e : eLevels) {
            int trueBound = exactTensorRankBound(singleVals, M, e);
            BigInteger[][] mulMat = buildPureW1TensorMatrix(cfg, M, t, e, secL, secR);
            MultiplierRankAudit.RectSnf mulSnf =
                    MultiplierRankAudit.smithNormalFormRectMod2e(mulMat, e, true);

            if (mulSnf.rankMod2e() > trueBound) {
                throw new AssertionError("Impossible: rank " + mulSnf.rankMod2e() + " > bound " + trueBound);
            }

            int sumR = 0, minR = Integer.MAX_VALUE, maxR = 0;
            for (int tr = 0; tr < randTrials; tr++) {
                int[] rL = sampleFromPool(rng, pool, secL.length);
                int[] rR = sampleFromPool(rng, pool, secR.length);
                BigInteger[][] rMat = buildPureW1TensorMatrix(cfg, M, t, e, rL, rR);
                int rk = MultiplierRankAudit.smithNormalFormRectMod2e(rMat, e, false).rankMod2e();
                sumR += rk;
                minR = Math.min(minR, rk);
                maxR = Math.max(maxR, rk);
            }

            int show = Math.min(10, mulSnf.valuations().length);
            System.out.printf("  mod 2^%2d: MUL=%2d | RAND=%5.2f [%2d..%2d] | exact W1^M bound=%2d | v2=%s%n",
                    e, mulSnf.rankMod2e(), (double) sumR / randTrials, minR, maxR, trueBound,
                    Arrays.toString(Arrays.copyOf(mulSnf.valuations(), show)));
        }
    }

    public static void main(String[] args) {
        Random rng = new Random(20261215L);

        // 1. RNS k=7 N=11413 (101 x 113), interior cut {5} | {7} -> 10 cut wires (a=5, M=2)
        MulBtnCompiler.BtnGraph rns7 = MulBtnCompiler.compileRnsCrt(7, 11413, new int[]{5, 7, 11, 13, 17});
        boolean[] L7 = new boolean[rns7.gates.size()];
        boolean[] R7 = new boolean[rns7.gates.size()];
        for (int i = 0; i < rns7.gates.size(); i++) {
            int tag = rns7.gates.get(i).groupTag();
            L7[i] = (tag == 0);
            R7[i] = (tag == 1);
        }
        MultiplierRankAudit.CutSupports cut7 =
                MultiplierRankAudit.extractBlockCut("RNS k=7 N=11413 {5}|{7}", rns7, L7, R7);

        // Natural ordering: pkt0 = p[1..5], pkt1 = q[1..5]
        auditPureCrossing("RNS k=7 {5}|{7} Natural [p|q]", 5, 2, 1,
                cut7.leftSupport(), cut7.rightSupport(), new int[]{18, 22, 26, 30, 34}, 20, rng);

        // Interleaved ordering: pkt0 = [p1,q1,p2,q2,p3], pkt1 = [q3,p4,q4,p5,q5]
        int[] interleave10 = {0, 5, 1, 6, 2, 7, 3, 8, 4, 9};
        auditPureCrossing("RNS k=7 {5}|{7} Interleaved", 5, 2, 1,
                permuteSupport(cut7.leftSupport(), interleave10),
                permuteSupport(cut7.rightSupport(), interleave10),
                new int[]{18, 22, 26, 30, 34}, 20, rng);

        // 2. Shell i=1 (t=2) on RNS k=7 {5}|{7}
        auditPureCrossing("RNS k=7 {5}|{7} Natural shell i=1", 5, 2, 2,
                cut7.leftSupport(), cut7.rightSupport(), new int[]{14, 18, 22, 26}, 20, rng);

        // 3. RNS k=6 N=2491 (47 x 53), {5}|{7} -> 8 cut wires (a=4, M=2)
        MulBtnCompiler.BtnGraph rns6 = MulBtnCompiler.compileRnsCrt(6, 2491, new int[]{5, 7, 11, 13});
        boolean[] L6 = new boolean[rns6.gates.size()];
        boolean[] R6 = new boolean[rns6.gates.size()];
        for (int i = 0; i < rns6.gates.size(); i++) {
            int tag = rns6.gates.get(i).groupTag();
            L6[i] = (tag == 0);
            R6[i] = (tag == 1);
        }
        MultiplierRankAudit.CutSupports cut6 =
                MultiplierRankAudit.extractBlockCut("RNS k=6 N=2491 {5}|{7}", rns6, L6, R6);
        auditPureCrossing("RNS k=6 {5}|{7} Natural [p|q]", 4, 2, 1,
                cut6.leftSupport(), cut6.rightSupport(), new int[]{14, 16, 18, 22}, 20, rng);
    }
}
