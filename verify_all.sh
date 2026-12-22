#!/usr/bin/env bash
set -euo pipefail

# =============================================================================
# verify_all.sh — Compile, execute, canonicalize, and verify factoring-barriers-audit
#
# Usage:
#   ./verify_all.sh --check           # Primary read-only release check (manifests, 19-log bijection, replay & diff)
#   ./verify_all.sh --check --only X  # Verify manifests/bijection and replay a single suite X
#   ./verify_all.sh --quick           # Reduced 8-suite subset (scratch logs in logs/partial/; does not touch manifests)
#   ./verify_all.sh                   # Maintainer full regeneration: build, run all 19 suites, staged regeneration of logs & SHA256SUMS
# =============================================================================

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT_DIR"

MODE="generate"
QUICK=0
ONLY_CLASS=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --check) MODE="check"; shift ;;
    --quick) QUICK=1; shift ;;
    --only) ONLY_CLASS="${2:?Missing class name after --only}"; shift 2 ;;
    -h|--help)
      sed -n '4,12p' "$0"
      exit 0
      ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
done

# Portable SHA-256 generator (standard 2-space format)
if command -v sha256sum >/dev/null 2>&1; then
  SHA256_GEN() { sha256sum "$@"; }
elif command -v shasum >/dev/null 2>&1; then
  SHA256_GEN() { shasum -a 256 "$@"; }
else
  echo "Error: neither sha256sum nor shasum found." >&2
  exit 1
fi

LAB_DIRS=(
  approx-frobenius-lab
  cauchy-hermite-factor
  class-group-lab
  det-factor-lab
  divisor-cover-lab
  gnfs-poly-evolve
  rank3-elliptic-lab
  regev-soft-hom-lab
)

# Fixed 21-file Java source inventory (19 executable suites + 2 shared core modules)
EXPECTED_JAVA_FILES=(
  "approx-frobenius-lab/src/ApproxFrobeniusBench.java"
  "cauchy-hermite-factor/src/CauchyHermiteCore.java"
  "cauchy-hermite-factor/src/MulBtnCompiler.java"
  "cauchy-hermite-factor/src/MultiplierRankAudit.java"
  "cauchy-hermite-factor/src/PureCrossingAudit.java"
  "class-group-lab/src/ClassGroupBarrierAudit.java"
  "det-factor-lab/src/CoppersmithBarrierAudit.java"
  "det-factor-lab/src/MulderHittmeirAuditV2.java"
  "det-factor-lab/src/MulderHittmeirLab.java"
  "det-factor-lab/src/StructuredFmeProbe.java"
  "divisor-cover-lab/src/DicksonCycloProbe.java"
  "divisor-cover-lab/src/DivisorCoverLab.java"
  "gnfs-poly-evolve/src/Baselines.java"
  "gnfs-poly-evolve/src/GnfsPolyScorer.java"
  "gnfs-poly-evolve/src/PolyEvolver.java"
  "gnfs-poly-evolve/src/SmoothnessBench.java"
  "rank3-elliptic-lab/src/Genus1EllipticNetProbe.java"
  "rank3-elliptic-lab/src/QuadraticImageSieveAudit.java"
  "rank3-elliptic-lab/src/Rank3PowerDivisorAudit.java"
  "rank3-elliptic-lab/src/Rank3SecondVectorAudit.java"
  "regev-soft-hom-lab/src/SoftHomRegevProbe.java"
)

# All 19 deterministic runnable audit suites (DIR:CLASS)
CORE_SUITES=(
  "cauchy-hermite-factor:PureCrossingAudit"
  "cauchy-hermite-factor:MultiplierRankAudit"
  "gnfs-poly-evolve:SmoothnessBench"
  "gnfs-poly-evolve:GnfsPolyScorer"
  "gnfs-poly-evolve:Baselines"
  "gnfs-poly-evolve:PolyEvolver"
  "det-factor-lab:CoppersmithBarrierAudit"
  "det-factor-lab:StructuredFmeProbe"
  "det-factor-lab:MulderHittmeirLab"
  "det-factor-lab:MulderHittmeirAuditV2"
  "approx-frobenius-lab:ApproxFrobeniusBench"
  "regev-soft-hom-lab:SoftHomRegevProbe"
  "class-group-lab:ClassGroupBarrierAudit"
  "divisor-cover-lab:DivisorCoverLab"
  "divisor-cover-lab:DicksonCycloProbe"
  "rank3-elliptic-lab:Rank3SecondVectorAudit"
  "rank3-elliptic-lab:Rank3PowerDivisorAudit"
  "rank3-elliptic-lab:Genus1EllipticNetProbe"
  "rank3-elliptic-lab:QuadraticImageSieveAudit"
)

QUICK_SUITES=(
  "class-group-lab:ClassGroupBarrierAudit"
  "det-factor-lab:MulderHittmeirLab"
  "det-factor-lab:MulderHittmeirAuditV2"
  "divisor-cover-lab:DicksonCycloProbe"
  "rank3-elliptic-lab:Rank3SecondVectorAudit"
  "rank3-elliptic-lab:Rank3PowerDivisorAudit"
  "rank3-elliptic-lab:Genus1EllipticNetProbe"
  "rank3-elliptic-lab:QuadraticImageSieveAudit"
)

if [[ $QUICK -eq 1 ]]; then
  SUITES=("${QUICK_SUITES[@]}")
else
  SUITES=("${CORE_SUITES[@]}")
fi

IS_PARTIAL=0
if [[ $QUICK -eq 1 ]] || [[ -n "$ONLY_CLASS" ]]; then
  IS_PARTIAL=1
fi

# Validate --only before doing any compilation work
if [[ -n "$ONLY_CLASS" ]]; then
  FOUND_ONLY=0
  for entry in "${SUITES[@]}"; do
    if [[ "${entry##*:}" == "$ONLY_CLASS" ]]; then
      FOUND_ONLY=1
      break
    fi
  done
  if [[ $FOUND_ONLY -eq 0 ]]; then
    echo "ERROR: --only '$ONLY_CLASS' does not match any selected suite." >&2
    exit 1
  fi
fi

# Strict portable SHA-256 manifest verifier:
# Rejects missing files, malformed digest lines, duplicate entries, missing/extra paths, and hash mismatches.
verify_manifest_strict() {
  local manifest="$1"
  shift
  python3 - "$manifest" "$@" <<'MANIFEST_PY'
import hashlib, os, re, sys

manifest = sys.argv[1]
expected = sys.argv[2:]
if not os.path.isfile(manifest):
    print(f"  ERROR: {manifest} not found.", file=sys.stderr)
    sys.exit(1)

raw_lines = open(manifest, "r", encoding="utf-8", errors="strict").read().splitlines()
LINE_RE = re.compile(r"^([0-9a-f]{64})  (\S+)$")

seen = {}
for idx, line in enumerate(raw_lines, 1):
    m = LINE_RE.match(line)
    if not m:
        print(f"  ERROR: {manifest}:{idx}: malformed checksum line: {line!r}", file=sys.stderr)
        sys.exit(1)
    digest, relpath = m.group(1), m.group(2)
    if relpath in seen:
        print(f"  ERROR: {manifest}:{idx}: duplicate path entry: {relpath}", file=sys.stderr)
        sys.exit(1)
    seen[relpath] = digest

exp_set = set(expected)
got_set = set(seen.keys())
if got_set != exp_set or len(raw_lines) != len(expected):
    missing = sorted(exp_set - got_set)
    extra = sorted(got_set - exp_set)
    print(f"  ERROR: {manifest} does not match exact {len(expected)}-path inventory.", file=sys.stderr)
    if missing:
        print(f"    Missing: {missing}", file=sys.stderr)
    if extra:
        print(f"    Extra  : {extra}", file=sys.stderr)
    sys.exit(1)

fails = 0
for relpath in expected:
    if not os.path.isfile(relpath):
        print(f"  {relpath}: FAILED open or read", file=sys.stderr)
        fails += 1
        continue
    h = hashlib.sha256()
    with open(relpath, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    actual = h.hexdigest()
    if actual != seen[relpath]:
        print(f"  {relpath}: FAILED (checksum mismatch)", file=sys.stderr)
        fails += 1

if fails > 0:
    print(f"  ERROR: {manifest}: {fails} computed checksum(s) did NOT match.", file=sys.stderr)
    sys.exit(1)
print(f"  OK: {manifest} ({len(expected)}/{len(expected)} strict SHA-256 entries verified)")
MANIFEST_PY
}

# Verify physical Java tree matches fixed 21-file inventory (no missing/untracked .java files)
EXP_JAVA_STR=$(printf '%s\n' "${EXPECTED_JAVA_FILES[@]}" | LC_ALL=C sort)
GOT_JAVA_STR=$(find "${LAB_DIRS[@]}" -path "*/src/*.java" -type f | LC_ALL=C sort)
if [[ "$EXP_JAVA_STR" != "$GOT_JAVA_STR" ]]; then
  echo "  ERROR: Java source files on disk do not match fixed 21-file inventory." >&2
  diff -u <(printf "%s\n" "$EXP_JAVA_STR") <(printf "%s\n" "$GOT_JAVA_STR") >&2 || true
  exit 1
fi

# -----------------------------------------------------------------------------
# 0. Pre-flight strict manifest & bijection verification in --check mode
# -----------------------------------------------------------------------------
if [[ "$MODE" == "check" ]]; then
  echo "=== [0/4] Pre-flight verifying SHA256SUMS.src, SHA256SUMS.canonical & log bijection ==="
  EXP_SRC_PATHS=(
    "${EXPECTED_JAVA_FILES[@]}"
    "verify_all.sh"
    "README.md"
    "factoring_barriers_note.tex"
    "SHA256SUMS.canonical"
  )
  EXP_CANON_PATHS=()
  while IFS= read -r f; do EXP_CANON_PATHS+=("$f"); done < <(
    for e in "${CORE_SUITES[@]}"; do echo "logs/canonical/${e##*:}.txt"; done | LC_ALL=C sort
  )
  verify_manifest_strict SHA256SUMS.src "${EXP_SRC_PATHS[@]}"
  verify_manifest_strict SHA256SUMS.canonical "${EXP_CANON_PATHS[@]}"

  EXP_LOGS=$(printf '%s\n' "${EXP_CANON_PATHS[@]}")
  GOT_LOGS=$(find logs/canonical -maxdepth 1 -name "*.txt" -type f | LC_ALL=C sort)
  if [[ "$EXP_LOGS" != "$GOT_LOGS" ]]; then
    echo "  ERROR: logs/canonical/*.txt does not match CORE_SUITES bijection." >&2
    diff -u <(printf "%s\n" "$EXP_LOGS") <(printf "%s\n" "$GOT_LOGS") >&2 || true
    exit 1
  fi
  echo "  Manifests and 19-log bijection verified."
  echo ""
fi

# Temp workspace cleaned automatically on exit
WORK_TMP="$(mktemp -d "${TMPDIR:-/tmp}/fba_work.XXXXXX")"
trap 'rm -rf -- "$WORK_TMP"' EXIT

# -----------------------------------------------------------------------------
# 1. Compile all 21 Java source files across all 8 sub-labs (--release 21)
#    In --check mode, compile into $WORK_TMP/out to keep the repo tree read-only.
# -----------------------------------------------------------------------------
echo "=== [1/4] Compiling all 8 sub-labs (--release 21 -Xlint:unchecked,rawtypes -Werror) ==="
java -version 2>&1 | grep -iE "version|openjdk|runtime" | head -n 2 || true
TOTAL_FILES=0
for d in "${LAB_DIRS[@]}"; do
  if [[ "$MODE" == "check" ]]; then
    out_dir="$WORK_TMP/out/$d"
    mkdir -p "$out_dir"
  else
    out_dir="$d/out"
    rm -rf -- "$out_dir" && mkdir -p "$out_dir"
  fi
  files=("$d"/src/*.java)
  TOTAL_FILES=$((TOTAL_FILES + ${#files[@]}))
  javac --release 21 -Xlint:unchecked,rawtypes -Werror -d "$out_dir" "${files[@]}"
  printf "  OK: %-24s (%d files)\n" "$d" "${#files[@]}"
done
echo "  Compiled $TOTAL_FILES Java source files cleanly."

# -----------------------------------------------------------------------------
# 2. Strict Canonicalizer: strips ONLY whitelisted ms timing columns and
#    unit-tagged ms timings; never scrubs headers, math values, or verdicts
# -----------------------------------------------------------------------------
canonicalize_log() {
  local raw_in="$1"
  local canon_out="$2"
  python3 - "$raw_in" "$canon_out" <<'CANON_PY'
import re, sys

raw_path, canon_path = sys.argv[1], sys.argv[2]
lines = open(raw_path, "r", encoding="utf-8", errors="strict").read().splitlines()

# Exact lowercase header whitelist for timing columns (update explicitly if a future suite adds a new header)
TIMING_HEADERS = {
    "ms",
    "avg ms",
    "stange ms",
    "montg ms",
    "avg ms (unf/siev)",
}
RULE_LINE_RE   = re.compile(r"^\s*-+(?:\+-+)+\s*$")
TIMING_CELL_RE = re.compile(
    r"^\d+(?:\.\d+)?(?:\s*(?:ms|s|sec|secs))?"
    r"(?:\s*/\s*\d+(?:\.\d+)?(?:\s*(?:ms|s|sec|secs))?)?$"
)

out = []
active_timing_cols = set()
expected_cols = 0

def scrub_inline(s: str) -> str:
    s = re.sub(r"\(\s*\d+(?:\.\d+)?\s*ms\s*\)", "(<TIME>)", s)
    s = re.sub(r"([,|])\s*\d+(?:\.\d+)?\s*ms\b", r"\1 <TIME>", s)
    s = re.sub(r"(?<![=\s])\s+\d+(?:\.\d+)?\s*ms\b", " <TIME>", s)
    s = re.sub(
        r"(?i)(\b(?:(?:in|elapsed)\s+|time\s*[:=]\s*))\d+(?:\.\d+)?\s*(?:ms|s|sec|secs)\b",
        r"\1<TIME>",
        s,
    )
    return s

n = len(lines)
for idx, line in enumerate(lines):
    stripped = line.strip()

    if idx + 1 < n and RULE_LINE_RE.match(lines[idx + 1]):
        active_timing_cols = set()
        expected_cols = 0
        out.append(line)
        continue

    if RULE_LINE_RE.match(line):
        active_timing_cols = set()
        expected_cols = 0
        if idx > 0 and lines[idx - 1].strip():
            prev = lines[idx - 1]
            plus_pos = [i for i, ch in enumerate(line) if ch == "+"]
            bounds = [0] + [p + 1 for p in plus_pos] + [max(len(prev), len(line))]
            slices = []
            for k in range(len(bounds) - 1):
                start = bounds[k]
                end = plus_pos[k] if k < len(plus_pos) else len(prev)
                slices.append(prev[start:end].strip())
            tcols = {k for k, h in enumerate(slices) if re.sub(r"\s+", " ", h.strip().lower()) in TIMING_HEADERS}
            if tcols:
                active_timing_cols = tcols
                expected_cols = len(slices)
        out.append(line)
        continue

    if not stripped or stripped.startswith("===") or stripped.startswith("###"):
        active_timing_cols = set()
        expected_cols = 0
        out.append(scrub_inline(line))
        continue

    if active_timing_cols and "|" in line:
        parts = line.split("|")
        if len(parts) == expected_cols:
            valid_timing_row = True
            for col in active_timing_cols:
                cell = parts[col].strip()
                if cell and not TIMING_CELL_RE.match(cell):
                    valid_timing_row = False
                    break
            if valid_timing_row:
                for col in active_timing_cols:
                    if parts[col].strip():
                        parts[col] = " <TIME> " if col < len(parts) - 1 else " <TIME>"
            else:
                active_timing_cols = set()
                expected_cols = 0
            line = "|".join(parts)
        else:
            active_timing_cols = set()
            expected_cols = 0
    elif active_timing_cols:
        active_timing_cols = set()
        expected_cols = 0

    out.append(scrub_inline(line))

open(canon_path, "w", encoding="utf-8").write("\n".join(out) + "\n")
CANON_PY
}

# -----------------------------------------------------------------------------
# 3. Execute selected suites (pinned UTF-8 & US-English decimal locale)
# -----------------------------------------------------------------------------
if [[ "$MODE" == "check" ]]; then
  WORK_RAW="$WORK_TMP/raw"
  WORK_CANON="$WORK_TMP/canonical"
elif [[ $IS_PARTIAL -eq 1 ]]; then
  WORK_RAW="$ROOT_DIR/logs/partial/raw"
  WORK_CANON="$ROOT_DIR/logs/partial/canonical"
else
  # Full generate stages logs in temp dir first, swapping atomically after all 19 pass
  WORK_RAW="$WORK_TMP/stage_raw"
  WORK_CANON="$WORK_TMP/stage_canonical"
fi
mkdir -p "$WORK_RAW" "$WORK_CANON"

echo ""
echo "=== [2/4] Running verification suites (mode=$MODE) ==="
EXECUTED=()
EXPECTED_COUNT=0
for entry in "${SUITES[@]}"; do
  dir="${entry%%:*}"
  cls="${entry##*:}"
  if [[ -n "$ONLY_CLASS" && "$cls" != "$ONLY_CLASS" ]]; then
    continue
  fi
  EXPECTED_COUNT=$((EXPECTED_COUNT + 1))
  if [[ "$MODE" == "check" ]]; then
    cp_dir="$WORK_TMP/out/$dir"
  else
    cp_dir="$dir/out"
  fi
  JAVAP_OUT="$(javap -cp "$cp_dir" "$cls" 2>/dev/null || true)"
  if [[ "$JAVAP_OUT" != *"public static void main(java.lang.String[])"* ]]; then
    echo "  ERROR: $dir/$cls missing required public static void main(String[])" >&2
    exit 1
  fi
  printf "  RUN : %-24s -> %-26s ... " "$dir" "$cls"
  t_start=$(python3 -c 'import time; print(time.monotonic())')
  java -ea -Dstdout.encoding=UTF-8 -Duser.language=en -Duser.country=US -cp "$cp_dir" "$cls" > "$WORK_RAW/$cls.log"
  t_end=$(python3 -c 'import time; print(time.monotonic())')
  canonicalize_log "$WORK_RAW/$cls.log" "$WORK_CANON/$cls.txt"
  elapsed=$(python3 -c "print(f'{$t_end - $t_start:.2f}s')")
  echo "OK ($elapsed)"
  EXECUTED+=("$cls")
done

if [[ ${#EXECUTED[@]} -eq 0 ]]; then
  echo "Error: no matching suites executed (check --only '$ONLY_CLASS')." >&2
  exit 1
fi
if [[ ${#EXECUTED[@]} -ne $EXPECTED_COUNT ]]; then
  echo "Error: expected $EXPECTED_COUNT suites, executed ${#EXECUTED[@]}." >&2
  exit 1
fi
if [[ $IS_PARTIAL -eq 0 && ${#EXECUTED[@]} -ne ${#CORE_SUITES[@]} ]]; then
  echo "Error: full mode expected ${#CORE_SUITES[@]} suites, executed ${#EXECUTED[@]}." >&2
  exit 1
fi

# -----------------------------------------------------------------------------
# 4. Generate or diff canonical outputs & manifests
# -----------------------------------------------------------------------------
echo ""
if [[ "$MODE" == "generate" ]]; then
  if [[ $IS_PARTIAL -eq 1 ]]; then
    echo "=== [3/4] Partial generate mode (--quick / --only): skipping SHA256SUMS.* rewrite ==="
    echo "  Wrote ${#EXECUTED[@]} scratch log(s) under logs/partial/ (committed logs/canonical/ untouched). Use --check --only <Class> to verify."
    exit 0
  fi

  # Pre-validate required root files before touching committed logs
  [[ -f "README.md" ]] || { echo "Error: README.md missing in repo root." >&2; exit 1; }
  [[ -f "factoring_barriers_note.tex" ]] || { echo "Error: factoring_barriers_note.tex missing in repo root." >&2; exit 1; }
  # Stage-and-replace committed logs only after all 19 suites succeed, and clean logs/partial
  rm -rf -- "$ROOT_DIR/logs/partial" "$ROOT_DIR/logs/raw" "$ROOT_DIR/logs/canonical"
  mkdir -p "$ROOT_DIR/logs"
  mv "$WORK_RAW" "$ROOT_DIR/logs/raw"
  mv "$WORK_CANON" "$ROOT_DIR/logs/canonical"

  echo "=== [3/4] Writing SHA256SUMS.canonical (timing-scrubbed reproducibility manifest) ==="
  CANON_LIST=()
  while IFS= read -r f; do CANON_LIST+=("$f"); done < <(
    for e in "${CORE_SUITES[@]}"; do echo "logs/canonical/${e##*:}.txt"; done | LC_ALL=C sort
  )
  SHA256_GEN "${CANON_LIST[@]}" > SHA256SUMS.canonical
  echo "  Wrote SHA256SUMS.canonical (${#CANON_LIST[@]} entries)."

  echo "=== [4/4] Writing SHA256SUMS.src (source, manuscript & manifest integrity) ==="
  SRC_LIST=("${EXPECTED_JAVA_FILES[@]}" "verify_all.sh")
  [[ -f "README.md" ]] || { echo "Error: README.md missing in repo root." >&2; exit 1; }
  [[ -f "factoring_barriers_note.tex" ]] || { echo "Error: factoring_barriers_note.tex missing in repo root." >&2; exit 1; }
  SRC_LIST+=("README.md" "factoring_barriers_note.tex" "SHA256SUMS.canonical")
  SHA256_GEN "${SRC_LIST[@]}" > SHA256SUMS.src
  echo "  Wrote SHA256SUMS.src (${#SRC_LIST[@]} entries)."
  echo ""
  echo "Done. Raw provenance logs: logs/raw/ | Canonical reproducible logs: logs/canonical/"
else
  if [[ $IS_PARTIAL -eq 1 ]]; then
    echo "  NOTE: Partial check mode (--quick / --only); only executed suites are diffed."
  fi
  echo "=== [3/4] Diffing fresh canonical outputs against committed logs/canonical/ ==="
  FAILS=0
  for cls in "${EXECUTED[@]}"; do
    ref="logs/canonical/$cls.txt"
    got="$WORK_CANON/$cls.txt"
    if [[ ! -f "$ref" ]]; then
      echo "  MISSING reference canonical log: $ref"
      FAILS=$((FAILS + 1))
    elif diff -u "$ref" "$got" >/dev/null; then
      echo "  MATCH: $cls"
    else
      echo "  DIFF : $cls (first 30 lines of diff):"
      diff -u "$ref" "$got" | head -n 30 || true
      FAILS=$((FAILS + 1))
    fi
  done
  if [[ $FAILS -gt 0 ]]; then
    echo "Canonical verification FAILED ($FAILS mismatched suite(s))." >&2
    exit 1
  fi
  echo "=== [4/4] Verification summary ==="
  if [[ $IS_PARTIAL -eq 1 ]]; then
    echo "All ${#EXECUTED[@]} of ${#CORE_SUITES[@]} canonical outputs matched bit-for-bit (partial mode)."
  else
    echo "All ${#EXECUTED[@]} of ${#CORE_SUITES[@]} canonical outputs matched bit-for-bit."
  fi
fi
