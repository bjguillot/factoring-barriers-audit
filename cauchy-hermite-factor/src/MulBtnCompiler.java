import java.util.ArrayList;
import java.util.Arrays;
import java.util.BitSet;
import java.util.List;

/**
 * MulBtnCompiler (JDK 21+, tested on JDK 27)
 *
 * Compiles balanced k-bit integer factorization p * q = N (p < q, p and q odd
 * k-bit integers) into strictly parsimonious gate-level Boolean Tensor Networks
 * across two topologies:
 *   1. Schoolbook bit-slice multiplier (partial products + FA/HA + comparator)
 *   2. Small-prime RNS/CRT channel network (bit-level mod-m accumulators + checks)
 *
 * Verifies local gate determinism (structural parsimony), exact global count Z=1,
 * and end-to-end bit-by-bit factoring via CauchyHermiteCore.contractCutParityMod2.
 */
public final class MulBtnCompiler {

    // -------------------------------------------------------------------------
    // 1. Generic Gate-Level Parsimonious BTN Representation
    // -------------------------------------------------------------------------
    @FunctionalInterface
    public interface GateEval {
        /**
         * Given values of input wires (0/1), writes output wire values into outVals
         * and returns true iff the local gate constraint holds.
         */
        boolean eval(int[] inVals, int[] outVals);
    }

    public record Gate(
            String name,
            int groupTag,      // e.g. column index (schoolbook) or prime index (RNS); -1 = comparator
            int[] inWires,
            int[] outWires,
            GateEval fn
    ) {
        public boolean verifyLocalDeterminism() {
            int nIn = inWires.length;
            int nOut = outWires.length;
            if (nIn > 12) return true; // skip brute-force only if unexpectedly wide
            int[] inVals = new int[nIn];
            int[] outVals = new int[nOut];
            for (int mask = 0; mask < (1 << nIn); mask++) {
                for (int i = 0; i < nIn; i++) inVals[i] = (mask >>> i) & 1;
                Arrays.fill(outVals, -1);
                if (fn.eval(inVals, outVals)) {
                    for (int v : outVals) {
                        if (v != 0 && v != 1) return false;
                    }
                }
            }
            return true;
        }
    }

    public static final class BtnGraph {
        public final String topology;
        public final int k;
        public final long N;
        public final int const0Wire;
        public final int const1Wire;
        public final int[] pWires;         // length k, LSB to MSB
        public final int[] qWires;         // length k, LSB to MSB
        public final int[] freePrimary;    // free bits: p[1..k-2], q[1..k-2]
        public final List<Gate> gates = new ArrayList<>();
        private int nextWireId = 0;

        public BtnGraph(String topology, int k, long N) {
            this.topology = topology;
            this.k = k;
            this.N = N;
            this.const0Wire = newWire();
            this.const1Wire = newWire();
            this.pWires = new int[k];
            this.qWires = new int[k];
            pWires[0] = const1Wire;
            qWires[0] = const1Wire;
            pWires[k - 1] = const1Wire;
            qWires[k - 1] = const1Wire;

            int freeCount = Math.max(0, k - 2);
            this.freePrimary = new int[2 * freeCount];
            for (int i = 1; i < k - 1; i++) {
                pWires[i] = newWire();
                freePrimary[i - 1] = pWires[i];
            }
            for (int i = 1; i < k - 1; i++) {
                qWires[i] = newWire();
                freePrimary[freeCount + i - 1] = qWires[i];
            }
        }

        public int newWire() {
            return nextWireId++;
        }

        public int numWires() {
            return nextWireId;
        }

        public void addGate(String name, int groupTag, int[] inWires, int[] outWires, GateEval fn) {
            gates.add(new Gate(name, groupTag, inWires, outWires, fn));
        }

        /** Adds parsimonious MSB-to-LSB comparator enforcing p < q (groupTag = -1). */
        public void addLessThanComparator() {
            if (k <= 2) {
                // Only one odd k-bit number exists; p < q impossible
                addGate("CMP_FALSE", -1, new int[]{const0Wire}, new int[]{}, (in, out) -> false);
                return;
            }
            int eqWire = -1;
            for (int bit = k - 2; bit >= 1; bit--) {
                int nextEq = newWire();
                if (eqWire == -1) {
                    addGate("CMP_INIT_" + bit, -1,
                            new int[]{pWires[bit], qWires[bit]},
                            new int[]{nextEq},
                            (in, out) -> {
                                if (in[0] == 1 && in[1] == 0) return false;
                                out[0] = (in[0] == in[1]) ? 1 : 0;
                                return true;
                            });
                } else {
                    addGate("CMP_STEP_" + bit, -1,
                            new int[]{eqWire, pWires[bit], qWires[bit]},
                            new int[]{nextEq},
                            (in, out) -> {
                                if (in[0] == 1 && in[1] == 1 && in[2] == 0) return false;
                                out[0] = (in[0] == 1 && in[1] == in[2]) ? 1 : 0;
                                return true;
                            });
                }
                eqWire = nextEq;
            }
            addGate("CMP_NEQ", -1, new int[]{eqWire}, new int[]{}, (in, out) -> in[0] == 0);
        }

        /** Evaluates the entire DAG for fixed (p, q), returning 1 iff all gates pass. */
        public int evalFull(int p, int q) {
            int[] w = new int[nextWireId];
            Arrays.fill(w, -1);
            w[const0Wire] = 0;
            w[const1Wire] = 1;
            for (int i = 1; i < k - 1; i++) {
                w[pWires[i]] = (p >>> i) & 1;
                w[qWires[i]] = (q >>> i) & 1;
            }
            for (Gate g : gates) {
                int[] inVals = new int[g.inWires().length];
                for (int i = 0; i < inVals.length; i++) {
                    int val = w[g.inWires()[i]];
                    if (val == -1) {
                        throw new IllegalStateException("Unassigned wire in gate " + g.name());
                    }
                    inVals[i] = val;
                }
                int[] outVals = new int[g.outWires().length];
                if (!g.fn().eval(inVals, outVals)) return 0;
                for (int i = 0; i < outVals.length; i++) {
                    int wid = g.outWires()[i];
                    if (w[wid] != -1) {
                        throw new IllegalStateException("Wire driven twice: " + wid);
                    }
                    w[wid] = outVals[i];
                }
            }
            return 1;
        }

        /** Brute-force parsimony check across all odd k-bit (p, q). */
        public int[] certifyGlobalParsimony() {
            for (Gate g : gates) {
                if (!g.verifyLocalDeterminism()) {
                    throw new AssertionError("Non-deterministic gate: " + g.name());
                }
            }
            int count = 0;
            int foundP = -1, foundQ = -1;
            int lo = (1 << (k - 1)) | 1;
            int hi = (1 << k) - 1;
            for (int p = lo; p <= hi; p += 2) {
                for (int q = lo; q <= hi; q += 2) {
                    int v = evalFull(p, q);
                    boolean expected = ((long) p * q == N) && (p < q);
                    if ((v == 1) != expected) {
                        throw new AssertionError(String.format(
                                "BTN mismatch at N=%d, p=%d, q=%d: got=%d expected=%b",
                                N, p, q, v, expected));
                    }
                    if (v == 1) {
                        count++;
                        foundP = p;
                        foundQ = q;
                    }
                }
            }
            if (count != 1) {
                throw new AssertionError("Expected unique solution (count=1), got " + count);
            }
            return new int[]{foundP, foundQ};
        }
    }

    // -------------------------------------------------------------------------
    // 2. Topology 1: Schoolbook Carry-Save / Ripple Multiplier BTN
    // -------------------------------------------------------------------------
    public static BtnGraph compileSchoolbook(int k, long N) {
        BtnGraph g = new BtnGraph("Schoolbook", k, N);
        int numCols = 2 * k;
        @SuppressWarnings({"unchecked", "rawtypes"})
        List<Integer>[] cols = new List[numCols + 2];
        for (int c = 0; c < cols.length; c++) cols[c] = new ArrayList<>();

        // Partial products a_{i,j} = p_i & q_j
        for (int i = 0; i < k; i++) {
            for (int j = 0; j < k; j++) {
                int c = i + j;
                int pw = g.pWires[i];
                int qw = g.qWires[j];
                if (pw == g.const1Wire && qw == g.const1Wire) {
                    cols[c].add(g.const1Wire);
                } else if (pw == g.const1Wire) {
                    cols[c].add(qw);
                } else if (qw == g.const1Wire) {
                    cols[c].add(pw);
                } else {
                    int pp = g.newWire();
                    g.addGate("AND_" + i + "_" + j, c,
                            new int[]{pw, qw}, new int[]{pp},
                            (in, out) -> {
                                out[0] = in[0] & in[1];
                                return true;
                            });
                    cols[c].add(pp);
                }
            }
        }

        // Column-by-column adder reduction and output pinning to bits of N
        for (int c = 0; c < numCols; c++) {
            List<Integer> cur = cols[c];
            int step = 0;
            while (cur.size() >= 3) {
                int a = cur.remove(0);
                int b = cur.remove(0);
                int cin = cur.remove(0);
                int sum = g.newWire();
                int cout = g.newWire();
                g.addGate("FA_c" + c + "_" + (step++), c,
                        new int[]{a, b, cin}, new int[]{sum, cout},
                        (in, out) -> {
                            int s = in[0] + in[1] + in[2];
                            out[0] = s & 1;
                            out[1] = (s >>> 1) & 1;
                            return true;
                        });
                cur.add(sum);
                cols[c + 1].add(cout);
            }
            if (cur.size() == 2) {
                int a = cur.remove(0);
                int b = cur.remove(0);
                int sum = g.newWire();
                int cout = g.newWire();
                g.addGate("HA_c" + c + "_" + (step++), c,
                        new int[]{a, b}, new int[]{sum, cout},
                        (in, out) -> {
                            int s = in[0] + in[1];
                            out[0] = s & 1;
                            out[1] = (s >>> 1) & 1;
                            return true;
                        });
                cur.add(sum);
                cols[c + 1].add(cout);
            }
            int expectedBit = (int) ((N >>> c) & 1L);
            int bitWire = cur.get(0);
            g.addGate("PIN_N_" + c, c, new int[]{bitWire}, new int[]{},
                    (in, out) -> in[0] == expectedBit);
        }

        // Pin any overflow carries above bit 2k-1 to 0
        for (int idx = 0; idx < cols[numCols].size(); idx++) {
            int cw = cols[numCols].get(idx);
            g.addGate("PIN_OVF_" + idx, numCols - 1, new int[]{cw}, new int[]{},
                    (in, out) -> in[0] == 0);
        }

        g.addLessThanComparator();
        return g;
    }

    // -------------------------------------------------------------------------
    // 3. Topology 2: Small-Prime RNS / CRT Channel Multiplier BTN
    // -------------------------------------------------------------------------
    private static int[] addModAccumChain(BtnGraph g, int[] factorWires, int prime, int channelIdx, String tag) {
        int bits = 32 - Integer.numberOfLeadingZeros(prime - 1);
        int k = factorWires.length;
        int[] prev = null;

        // bit 0 is pinned to 1, so initial residue is 1 mod prime
        for (int j = 1; j < k; j++) {
            int weight = (1 << j) % prime;
            int[] next = new int[bits];
            for (int b = 0; b < bits; b++) next[b] = g.newWire();

            if (prev == null) {
                g.addGate("MOD_INIT_" + tag + "_p" + prime, channelIdx,
                        new int[]{factorWires[j]}, next,
                        (in, out) -> {
                            int val = (1 + in[0] * weight) % prime;
                            for (int b = 0; b < bits; b++) out[b] = (val >>> b) & 1;
                            return true;
                        });
            } else {
                int[] inW = new int[bits + 1];
                System.arraycopy(prev, 0, inW, 0, bits);
                inW[bits] = factorWires[j];
                g.addGate("MOD_ACC_" + tag + "_p" + prime + "_b" + j, channelIdx,
                        inW, next,
                        (in, out) -> {
                            int acc = 0;
                            for (int b = 0; b < bits; b++) acc |= (in[b] << b);
                            if (acc >= prime) return false;
                            int val = (acc + in[bits] * weight) % prime;
                            for (int b = 0; b < bits; b++) out[b] = (val >>> b) & 1;
                            return true;
                        });
            }
            prev = next;
        }
        return prev;
    }

    public static BtnGraph compileRnsCrt(int k, long N, int[] primes) {
        long maxProd = ((1L << k) - 1L) * ((1L << k) - 1L);
        long modProd = 1L;
        for (int m : primes) modProd *= m;
        if (modProd <= maxProd) {
            throw new IllegalArgumentException(
                    "RNS modulus product " + modProd + " must exceed (2^k - 1)^2 = " + maxProd);
        }

        BtnGraph g = new BtnGraph("RNS-CRT" + Arrays.toString(primes), k, N);
        for (int idx = 0; idx < primes.length; idx++) {
            int prime = primes[idx];
            int bits = 32 - Integer.numberOfLeadingZeros(prime - 1);
            int target = (int) (N % prime);

            int[] rp = addModAccumChain(g, g.pWires, prime, idx, "P");
            int[] rq = addModAccumChain(g, g.qWires, prime, idx, "Q");

            int[] mulIn = new int[2 * bits];
            System.arraycopy(rp, 0, mulIn, 0, bits);
            System.arraycopy(rq, 0, mulIn, bits, bits);

            g.addGate("MOD_MUL_p" + prime, idx, mulIn, new int[]{},
                    (in, out) -> {
                        int a = 0, b = 0;
                        for (int t = 0; t < bits; t++) {
                            a |= (in[t] << t);
                            b |= (in[bits + t] << t);
                        }
                        return a < prime && b < prime && ((a * b) % prime == target);
                    });
        }
        g.addLessThanComparator();
        return g;
    }

    // -------------------------------------------------------------------------
    // 4. Automatic Cut Extraction & Gate-Level Half-Tensor Projection
    // -------------------------------------------------------------------------
    public static final class Bipartition {
        public final BtnGraph graph;
        public final boolean[] isLeftGate;
        public final int[] cutWires;
        public final int[] leftLocalFree;
        public final int[] rightLocalFree;
        private final boolean[] isCutWire;
        private final boolean[] isLeftOutput;
        private final boolean[] isRightOutput;

        public Bipartition(BtnGraph graph, boolean[] isLeftGate) {
            this.graph = graph;
            this.isLeftGate = isLeftGate.clone();
            int nW = graph.numWires();
            BitSet touchedL = new BitSet(nW);
            BitSet touchedR = new BitSet(nW);
            this.isLeftOutput = new boolean[nW];
            this.isRightOutput = new boolean[nW];

            for (int gi = 0; gi < graph.gates.size(); gi++) {
                Gate g = graph.gates.get(gi);
                BitSet side = isLeftGate[gi] ? touchedL : touchedR;
                for (int w : g.inWires()) side.set(w);
                for (int w : g.outWires()) {
                    side.set(w);
                    if (isLeftGate[gi]) isLeftOutput[w] = true;
                    else isRightOutput[w] = true;
                }
            }

            List<Integer> cuts = new ArrayList<>();
            this.isCutWire = new boolean[nW];
            for (int w = 0; w < nW; w++) {
                if (w == graph.const0Wire || w == graph.const1Wire) continue;
                if (touchedL.get(w) && touchedR.get(w)) {
                    cuts.add(w);
                    isCutWire[w] = true;
                }
            }
            this.cutWires = cuts.stream().mapToInt(Integer::intValue).toArray();

            List<Integer> lFree = new ArrayList<>();
            List<Integer> rFree = new ArrayList<>();
            for (int w : graph.freePrimary) {
                if (isCutWire[w]) continue;
                if (touchedL.get(w)) lFree.add(w);
                if (touchedR.get(w)) rFree.add(w);
            }
            this.leftLocalFree = lFree.stream().mapToInt(Integer::intValue).toArray();
            this.rightLocalFree = rFree.stream().mapToInt(Integer::intValue).toArray();
        }

        /**
         * Projects Left or Right subgraph onto the 2^(paddedBits) cut-state space.
         * Optional p-prefix pinning (top pinnedBits of p's free bits must equal
         * prefixVal) is enforced on the Right side, which holds the comparator
         * and therefore always touches every free bit of p.
         */
        public int[] projectSide(boolean sideIsLeft, int paddedBits, int prefixMaskP, int prefixValP) {
            int cw = cutWires.length;
            if (paddedBits < cw) {
                throw new IllegalArgumentException("paddedBits=" + paddedBits + " < cutWidth=" + cw);
            }
            int[] tensor = new int[1 << paddedBits];
            int[] localFree = sideIsLeft ? leftLocalFree : rightLocalFree;
            boolean[] sideOut = sideIsLeft ? isLeftOutput : isRightOutput;

            int[] cutPosByWire = new int[graph.numWires()];
            Arrays.fill(cutPosByWire, -1);
            for (int b = 0; b < cw; b++) cutPosByWire[cutWires[b]] = b;

            int nW = graph.numWires();
            int[] w = new int[nW];

            for (int cutState = 0; cutState < (1 << cw); cutState++) {
                int count = 0;
                for (int localMask = 0; localMask < (1 << localFree.length); localMask++) {
                    Arrays.fill(w, -1);
                    w[graph.const0Wire] = 0;
                    w[graph.const1Wire] = 1;

                    // Seed cut wires that are NOT produced by this side
                    for (int b = 0; b < cw; b++) {
                        int wid = cutWires[b];
                        if (!sideOut[wid]) {
                            w[wid] = (cutState >>> b) & 1;
                        }
                    }
                    // Seed free primary bits local to this side
                    for (int i = 0; i < localFree.length; i++) {
                        w[localFree[i]] = (localMask >>> i) & 1;
                    }

                    // Optional prefix check on Right side
                    boolean ok = true;
                    if (!sideIsLeft && prefixMaskP != 0) {
                        int pVal = 0;
                        for (int bit = 0; bit < graph.k; bit++) {
                            int bitVal = w[graph.pWires[bit]];
                            if (bitVal == -1) {
                                throw new IllegalStateException("Prefix bit of p not visible on Right side");
                            }
                            pVal |= (bitVal << bit);
                        }
                        if ((pVal & prefixMaskP) != prefixValP) ok = false;
                    }

                    for (int gi = 0; ok && gi < graph.gates.size(); gi++) {
                        if (isLeftGate[gi] != sideIsLeft) continue;
                        Gate g = graph.gates.get(gi);
                        int[] inVals = new int[g.inWires().length];
                        for (int i = 0; i < inVals.length; i++) {
                            int val = w[g.inWires()[i]];
                            if (val == -1) {
                                throw new IllegalStateException(
                                        "Non-DAG cut dependency at gate " + g.name());
                            }
                            inVals[i] = val;
                        }
                        int[] outVals = new int[g.outWires().length];
                        if (!g.fn().eval(inVals, outVals)) {
                            ok = false;
                            break;
                        }
                        for (int i = 0; i < outVals.length; i++) {
                            int wid = g.outWires()[i];
                            int cPos = cutPosByWire[wid];
                            if (cPos != -1 && outVals[i] != ((cutState >>> cPos) & 1)) {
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
    }

    public static Bipartition schoolbookBitSliceCut(BtnGraph g, int maxLeftCol) {
        boolean[] isLeft = new boolean[g.gates.size()];
        for (int i = 0; i < g.gates.size(); i++) {
            int tag = g.gates.get(i).groupTag();
            isLeft[i] = (tag >= 0 && tag <= maxLeftCol);
        }
        return new Bipartition(g, isLeft);
    }

    public static Bipartition rnsChannelCut(BtnGraph g, int numLeftPrimes) {
        boolean[] isLeft = new boolean[g.gates.size()];
        for (int i = 0; i < g.gates.size(); i++) {
            int tag = g.gates.get(i).groupTag();
            isLeft[i] = (tag >= 0 && tag < numLeftPrimes);
        }
        return new Bipartition(g, isLeft);
    }

    // -------------------------------------------------------------------------
    // 5. End-to-End Cauchy-Hermite Prefix-Pinning Factoring Driver
    // -------------------------------------------------------------------------
    public static int factorViaCauchyHermite(
            Bipartition cut, CauchyHermiteCore.HermitePlan plan, int numPackets) {
        int paddedBits = numPackets * plan.cfg().a;
        int[] leftTensor = cut.projectSide(true, paddedBits, 0, 0);

        int k = cut.graph.k;
        int recoveredP = (1 << (k - 1)) | 1; // MSB=1, LSB=1 for odd k-bit balanced factor
        int prefixMask = (1 << (k - 1)) | 1;

        for (int bit = k - 2; bit >= 1; bit--) {
            int nextMask = prefixMask | (1 << bit);
            int candidate = recoveredP | (1 << bit);
            int[] rightTensor = cut.projectSide(false, paddedBits, nextMask, candidate);

            // Cross-check direct exact dot product vs. Cauchy-Hermite parity
            int exact = 0;
            for (int s = 0; s < leftTensor.length; s++) {
                exact += leftTensor[s] * rightTensor[s];
            }
            int chParity = CauchyHermiteCore.contractCutParityMod2(
                    plan, numPackets, leftTensor, rightTensor);
            if (chParity != (exact & 1)) {
                throw new AssertionError("Cauchy-Hermite parity mismatch at bit " + bit);
            }
            if (chParity == 1) recoveredP = candidate;
            prefixMask = nextMask;
        }
        return recoveredP;
    }

    // -------------------------------------------------------------------------
    // 6. Verification Suite
    // -------------------------------------------------------------------------
    public static void main(String[] args) {
        System.out.println("=== TEST 1: Gate-Level Parsimony Certification ===");
        long[][] cases = {
                {4, 143},  // 11 x 13
                {5, 323},  // 17 x 19
                {5, 391},  // 17 x 23
                {5, 667},  // 23 x 29
                {5, 899},  // 29 x 31
                {6, 2491}, // 47 x 53
                {6, 3599}  // 59 x 61
        };
        for (long[] tc : cases) {
            int k = (int) tc[0];
            long N = tc[1];
            BtnGraph sb = compileSchoolbook(k, N);
            int[] sbSol = sb.certifyGlobalParsimony();

            int[] primes = (k == 4) ? new int[]{5, 7, 11}
                    : (k == 5) ? new int[]{3, 5, 7, 11}
                    : new int[]{5, 7, 11, 13};
            BtnGraph rns = compileRnsCrt(k, N, primes);
            int[] rnsSol = rns.certifyGlobalParsimony();

            System.out.printf("  k=%d N=%4d (%2d x %2d): Schoolbook[%3d gates, %3d wires], "
                            + "RNS-CRT[%2d gates, %3d wires] [PARSIMONIOUS]%n",
                    k, N, sbSol[0], sbSol[1],
                    sb.gates.size(), sb.numWires(),
                    rns.gates.size(), rns.numWires());
        }

        System.out.println("\n=== TEST 2: Tapered Hermite Plan Summary (a=2 and a=3, M=2) ===");
        CauchyHermiteCore.HermitePlan planA2 =
                CauchyHermiteCore.buildHermitePlan(new CauchyHermiteCore.GridConfig(2, new int[]{3, 3}));
        CauchyHermiteCore.HermitePlan planA3 =
                CauchyHermiteCore.buildHermitePlan(new CauchyHermiteCore.GridConfig(3, new int[]{3, 2, 0}));
        System.out.printf("  a=2 (L=4, 4-bit cut), mults=[3,3]:   mass=%d, vMin=%2d, requiredBits=%2d%n",
                planA2.cfg().totalMass, planA2.vMin(), planA2.requiredBits());
        System.out.printf("  a=3 (L=8, 6-bit cut), mults=[3,2,0]: mass=%d, vMin=%2d, requiredBits=%2d%n",
                planA3.cfg().totalMass, planA3.vMin(), planA3.requiredBits());

        System.out.println("\n=== TEST 3: Honest Gate-Level Cauchy-Hermite Factoring ===");
        // k=4, N=143: RNS-CRT (4-bit cut, a=2) & Schoolbook (6-bit cut, a=3)
        BtnGraph rns143 = compileRnsCrt(4, 143, new int[]{5, 7, 11});
        Bipartition rnsCut143 = rnsChannelCut(rns143, 2);
        int pRns143 = factorViaCauchyHermite(rnsCut143, planA2, 2);
        System.out.printf("  N=143 RNS-CRT   (cut=%d bits -> a=2, M=2): p=%d, q=%d [%s]%n",
                rnsCut143.cutWires.length, pRns143, 143 / pRns143, pRns143 == 11 ? "PASS" : "FAIL");

        BtnGraph sb143 = compileSchoolbook(4, 143);
        Bipartition sbCut143 = schoolbookBitSliceCut(sb143, 2);
        int pSb143 = factorViaCauchyHermite(sbCut143, planA3, 2);
        System.out.printf("  N=143 Schoolbook (cut=%d bits -> a=3, M=2): p=%d, q=%d [%s]%n",
                sbCut143.cutWires.length, pSb143, 143 / pSb143, pSb143 == 11 ? "PASS" : "FAIL");

        // k=5 balanced semiprimes: both topologies fit cleanly in a 6-bit cut (a=3, M=2)
        for (long N : new long[]{323, 667, 899}) {
            BtnGraph rns = compileRnsCrt(5, N, new int[]{3, 5, 7, 11});
            Bipartition rnsCut = rnsChannelCut(rns, 2);
            int pRns = factorViaCauchyHermite(rnsCut, planA3, 2);

            BtnGraph sb = compileSchoolbook(5, N);
            Bipartition sbCut = schoolbookBitSliceCut(sb, 2);
            int pSb = factorViaCauchyHermite(sbCut, planA3, 2);

            boolean ok = (N % pRns == 0) && (pRns == pSb) && (pRns < N / pRns);
            System.out.printf("  N=%3d RNS(cut=%d) & Schoolbook(cut=%d) -> p=%2d, q=%2d [%s]%n",
                    N, rnsCut.cutWires.length, sbCut.cutWires.length, pRns, N / pRns,
                    ok ? "PASS" : "FAIL");
        }
    }
}

