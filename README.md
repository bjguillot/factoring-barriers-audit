# Empirical Complexity Barriers and Structural Bounds Across Ten Classical Integer Factorization Constructions

Reproducible JDK 21+ (verified on JDK 21 and JDK 27) computational audit suite and LaTeX manuscript accompanying the December 2026 technical note *"Empirical Complexity Barriers and Structural Bounds Across Ten Classical Integer Factorization Constructions"* (`v1.0`).

The repository contains **21 Java source files** (19 executable audit suites plus 2 shared core modules, `CauchyHermiteCore.java` and `MulBtnCompiler.java`) organized across **8 self-contained sub-labs**, an automated build/execution/canonicalization harness (`verify_all.sh`), timing-scrubbed reference logs (`logs/canonical/`), and SHA-256 integrity manifests (`SHA256SUMS.src`, `SHA256SUMS.canonical`).

---

## Quick Start

### Prerequisites
* **Java:** JDK 21 or newer (verified on JDK 21 on Linux x86-64 and JDK 27 on macOS ARM64; zero external JAR dependencies)
* **Python 3:** Used by `verify_all.sh` to scrub wall-clock timings for bit-for-bit canonical log comparison
* **pdfLaTeX (arXiv default) or LuaLaTeX (optional):** Used to recompile `factoring_barriers_note.tex`

### Run & Verify Everything
```bash
# 1. Compile all 21 Java files (--release 21 -Xlint:unchecked,rawtypes -Werror), run all 19 suites
#    with -ea -Dstdout.encoding=UTF-8 -Duser.language=en -Duser.country=US, and regenerate logs/raw/ (generated locally; intentionally not committed), logs/canonical/,
#    SHA256SUMS.canonical, and SHA256SUMS.src (which also hashes SHA256SUMS.canonical)
./verify_all.sh

# 2. Strictly verify SHA-256 manifests and diff fresh canonical outputs bit-for-bit
#    against logs/canonical/ (missing manifests or any mismatch exit nonzero)
./verify_all.sh --check
```

### Targeted Verification Options
```bash
./verify_all.sh --quick                    # Run reduced 8-suite subset (includes MulderHittmeirLab/V2; runtime depends on CPU cores)
./verify_all.sh --check --only MulderHittmeirLab  # Safe single-suite verify against committed logs
./verify_all.sh --help                     # Print script usage
```

### Compile the Manuscript (Optional)
```bash
pdflatex -interaction=nonstopmode -halt-on-error factoring_barriers_note.tex   # arXiv default (run 2x)
pdflatex -interaction=nonstopmode -halt-on-error factoring_barriers_note.tex
# Optional Unicode build (run 2x):
lualatex -interaction=nonstopmode -halt-on-error factoring_barriers_note.tex
lualatex -interaction=nonstopmode -halt-on-error factoring_barriers_note.tex
```

---

## Repository Layout

| Sub-Lab Directory | Runnable Audit Suites (19) & Shared Modules (2) | Audited Constructions & Barriers |
| :--- | :--- | :--- |
| `det-factor-lab/` | `CoppersmithBarrierAudit`<br>`StructuredFmeProbe`<br>`MulderHittmeirLab`<br>`MulderHittmeirAuditV2` | Laurent Taylor Wall-1 with untruncated Fincke–Pohst SVP (128–384b, `0/225` diffs vs. LLL); Coron bivariate Coppersmith Wall-2; exact unrounded 2D-Gauss Harvey–Hittmeir FME shifts; blind Mulder–Hittmeir factoring (28–72b) & 220/220 PRIME hits on $1.5\times$-widened $[q^{1/3},2q^{1/3}]$; $O(\log m)$ Klein-sail profiling (1,080 moduli incl. $\alpha=0.40$ Pollard–Strassen crossover); CRT uniqueness & 743,156-prime-candidate avoidance sieve; bounded-$\omega(d)$ within-modulus cross-proxy. |
| `rank3-elliptic-lab/` | `Rank3SecondVectorAudit`<br>`Rank3PowerDivisorAudit`<br>`Genus1EllipticNetProbe`<br>`QuadraticImageSieveAudit` | Centered-window blind (channel-attributed) & oracle-aided matched-modulus GFHP vs. Harvey–Hittmeir; higher-rank shift lattices with exact `BigInteger` $\det(MM^T)$ Gram-det factorization & subset-dropping consistency; norm-sorted Laurent $v_3$ escape; blind $N=p^r q$ ($r\in\{2,3,4\}$) factoring & 3-regime collapse across $\alpha \in [0.50, 0.90]$; genus-1 elliptic nets (strict Setup/Seed-GCD attribution, Stange vs. Montgomery, EDS MI, Sato–Tate); Stănică quadratic-image (QI) sieving, multi-target $k$-unions, & paired composed GFHP+QI. |
| `divisor-cover-lab/` | `DivisorCoverLab`<br>`DicksonCycloProbe` | Post-Hertner divisor covers with Chebyshev capacity ratios $(m^2\ln H)/\psi(n)$; univariate $x^k-y^k$ vs. monic Dickson $D_k(x,1)$ with numerical finite-grid CRT-cap check (`[CAP-OK]`); interleaved & bivariate $v=2$ covers; exhaustive $m^2$-pair Umans–Wang Clause (ii) prefactoring smoothness audit. |
| `cauchy-hermite-factor/` | `PureCrossingAudit`<br>`MultiplierRankAudit`<br>*(shared: `CauchyHermiteCore`, `MulBtnCompiler`)* | Flat-cut 2-adic Boolean Tensor Network (BTN) contraction, Cauchy–Schur 2-adic Smith valuations, exact $Z(0) \bmod 2$ recovery, pure-crossing & multiplier-rank audits. |
| `gnfs-poly-evolve/` | `SmoothnessBench`<br>`GnfsPolyScorer`<br>`Baselines`<br>`PolyEvolver` | Non-linear GNFS polynomial selection (`MAP-Elites` Prest–Zimmermann degree-(3,3) vs. Kleinjung (4,1)) with exact 3D LLL postcondition assertions (weighted Gram-determinant, size reduction, Lovász condition), recall-verified line sieving, and held-out 256b/512b Murphy $E$ evaluation. |
| `approx-frobenius-lab/` | `ApproxFrobeniusBench` | Linear special-$q$ LLL vs. monic bilinear splittings (`B1`, `B2`) on balanced degree-5 setups with exact coefficientwise $A(x)B(x)-F(x)=Q(x)$ certification and Dickman $\rho$ descent probabilities. |
| `class-group-lab/` | `ClassGroupBarrierAudit` | Imaginary quadratic class-group $\mathrm{Cl}(-kN)$ Euler-estimator, blind 2-torsion factoring, and genus-surrogate multiplier benchmarks. |
| `regev-soft-hom-lab/` | `SoftHomRegevProbe` | Single-modulus soft-homomorphism MI audit (30 QR-base tests + HGJ pairs) and oracle-aided $d=4$ Regev dual-lattice geometry benchmarks. |

Top-level artifacts:
* `factoring_barriers_note.tex` / `factoring_barriers_note.pdf` *(compiled artifact, not hashed in `SHA256SUMS.src`)* — Technical manuscript (December 2026)
* `verify_all.sh` — Full compilation (`--release 21 -Xlint:unchecked,rawtypes -Werror`), execution (`-ea -Dstdout.encoding=UTF-8 -Duser.language=en -Duser.country=US`), timing-scrubbing, and strict SHA-256 verification driver
* `logs/raw/` (generated locally; intentionally not committed) — Untouched provenance logs with wall-clock timings
* `logs/canonical/` — Timing-scrubbed deterministic reference logs
* `SHA256SUMS.src` & `SHA256SUMS.canonical` — Reproducibility manifests (`SHA256SUMS.src` hashes all 21 Java files, `verify_all.sh`, `README.md`, `factoring_barriers_note.tex`, and `SHA256SUMS.canonical`)

---

## Highlights of Verified Results

* **Fincke–Pohst SVP on Laurent Wall-1 (`CoppersmithBarrierAudit`):** Across 20 scale/shape rows (`128b` $n=20$, `192b` $n=10$, `256b` $n=10$, `384b` $n=5$; shapes `(1,1)`–`(3,3)`, 225 total instances), untruncated numerical Fincke–Pohst enumeration (exact `BigInteger` Gram–Schmidt & leaf norms, normalized `double` pruning with $10^{-5}$ slack, fatal on truncation, self-tested against `[-4,4]^d`/`[-3,3]^5` box brute force in dims 2–5 and planted unreduced bases in dims 3–6) matched LLL to the 22-step bisection resolution (`3.34e-8`) on every trial (`Med/Max |SVP - LLL| = 0.00000`, `0/225` diffs, `[SVP-ENUM]`).
* **Centered GFHP vs. Harvey–Hittmeir (`Rank3SecondVectorAudit`):** Blind factoring (EXP 1A) solved `28/28` balanced semiprimes (`32–44b`, zero `BASE-GCD` hits; `14/28` exact `ROOT` exits + `14/28` `BSGS` splits with BSGS-only `kBound = 18.0, 24.7, 57.0`). Oracle-aided matched-modulus work-proxy comparisons (EXP 1B, `64–112b`) gave a `2.09–2.43x` `Med25` advantage (`0.411–0.478x`), up to `2.72x` `Max25` (`0.368x` at 112b) and `2.59x` exact 64b global max (`0.386x`).
* **Power-Divisor Factoring $N = p^r q$ (`Rank3PowerDivisorAudit`):** Solved `180/180` blind instances (`r in {2,3,4}` given as public input, `64–112b`, zero `BASE-GCD` hits, full GCD accounting including extraction), and mapped the three-regime transition across the tested $\alpha \in [0.50, 0.90]$ grid for all three exponents $r \in \{2, 3, 4\}$ (**Regime 3** `2D Trivial-Sublattice Collapse` descriptive).
* **Mulder–Hittmeir $N^{1/6}$ (`MulderHittmeirLab`, `MulderHittmeirAuditV2`):** Blind proxy-interval factoring solved `22/22` instances (`7/7` at `28–40b`, plus `15/15` at `40–72b` [`12` `FME-gcd`, `3` `direct-modN`]); EXP 2 found `220/220` moduli admitting a prime divisor of $ap-bq$ in the $1.5\times$-widened interval $[q^{1/3}, 2q^{1/3}]$. Exact $O(\log m)$ Klein-sail profiling across **1,080 moduli** (including the exact $\alpha = 0.40$ Pollard–Strassen crossover at `80b, 96b, 112b`) stayed within $c(\ln) \le 0.714$; the 743,156-prime-candidate avoidance sieve sat within `1.03–1.05x` of the fixed-$T$ Rayleigh/Gumbel characteristic scale.
* **Divisor Covers & Clause (ii) Smoothness (`DivisorCoverLab`, `DicksonCycloProbe`):** `C = c = 1.0` setups sit at `0.97–1.00x` of the Chebyshev capacity barrier $2\beta + \alpha \ge 1$; all 8 `DicksonCycloProbe` rows sat below the numerical finite-grid CRT steering-budget reference (`[CAP-OK]`); and exhaustive all-$m^2$-pair smoothness at `65,536` (`1,600` pairs) measured `53.38%` / `48.56%` $n$-smoothness for 1D cyclotomic/Dickson covers vs. `1.00%` for random $S - T$ and `5.75%` for 2D Sum.
* **Genus-1 Elliptic Nets & Quadratic-Image Sieving (`Genus1EllipticNetProbe`, `QuadraticImageSieveAudit`):** Strict attribution confirmed `80/80` rank-2 elliptic net table splits (pooling rank-1 axes and mixed entries) (`24–32b`, `0` setup/seed-GCD hits). Blind QI factoring (EXP 3) solved `80/80` moduli with modeled `ModMul` ratios `0.855x, 0.730x, 1.031x, 1.077x`. Composed centered GFHP+QI (EXP 5A) solved `120/120` moduli (`40–48b`, `105` paired non-`ROOT` BSGS runs, charging `splitFromMultipleOfOrder`) with modeled `ModMul` ratios `1.175x, 1.011x, 1.231x`, while 48–80b scaling (EXP 5B) confirmed `0/280` true $j^*$ pruned and quantified the $\pm M_{\text{sieve}}/2$ shift inflation (`1.026x` at 48b, `0.890x` at 64b, `0.854x` at 80b for $S=\{5,7\}$; up to `14.52x` at $|S|=5$).
* **Imaginary Quadratic Class Groups (`ClassGroupBarrierAudit`):** Blind 2-torsion factoring solved `140/140` semiprimes (`32–56b`, OLS work-proxy slope `0.1705`); oracle-aided Euler RMS/theory ratios spanned `0.837`–`1.000` (ending at `0.968` at $X = 5{,}000$) against Euler-guided subgroup-order references ($X = 50\dots 5{,}000$), with an approximate $\sqrt{M}$ interleaved penalty and genus-only surrogate $<1$ iff admissible $k \in \{3, 15\}$.
* **GNFS Polynomial Evolution & Bilinear Splittings (`PolyEvolver`, `Baselines`, `ApproxFrobeniusBench`):** Numerically evaluated held-out Prest–Zimmermann degree-(3,3) Murphy $E$ averages `avgE = 1.5356681e-07` (`256b`) and `3.3892818e-13` (`512b`) under exact 3D LLL postcondition assertions (trailing Kleinjung `(4,1)` under the tested budgets), and verified exact coefficientwise $AB - F = Q$ in `ApproxFrobeniusBench`.

---

## Reproducibility & Integrity Model

* **Explicit blind vs. oracle separation:** Every suite labels strictly blind end-to-end factorers (receiving only public $N$, or $(N, r)$ for power divisors) separately from oracle-aided structural audits.
* **Unconditional runtime checks:** All 202 explicit integrity-check sites across the 21 files are unconditional `throw new AssertionError` statements (active regardless of `-ea`; `-ea` is retained in `verify_all.sh` by convention).
* **Deterministic canonicalization:** All suites use fixed PRNG seeds and pinned UTF-8 output (`-Dstdout.encoding=UTF-8`). `verify_all.sh` strips wall-clock timing fields into `logs/canonical/*.txt` while preserving all mathematical counts, ratios, norms, and verdicts, and `--check` requires both `SHA256SUMS.src` and `SHA256SUMS.canonical` to verify with zero diffs. SHA-256 manifests certify bit-for-bit snapshot reproducibility (anchored externally by the GitHub v1.0 release tag and Zenodo DOI `10.5281/zenodo.25492338`) rather than formal proof correctness.

---

## Citation

```bibtex
@misc{guillot2026factoringbarriers,
  author       = {Guillot, B. J.},
  title        = {Empirical Complexity Barriers and Structural Bounds Across Ten Classical Integer Factorization Constructions},
  year         = {2026},
  month        = dec,
  version      = {v1.0},
  howpublished = {GitHub / Zenodo},
  doi          = {10.5281/zenodo.25492338},
  url          = {https://github.com/bjguillot/factoring-barriers-audit}
}
```
