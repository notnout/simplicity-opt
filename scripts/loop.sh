#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

STRICT=0
LOG=0
ONLY=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --strict) STRICT=1; shift ;;
    --log) LOG=1; shift ;;
    --only) ONLY="$2"; shift 2 ;;
    *) echo "Unknown flag: $1"; exit 2 ;;
  esac
done

CACHE_FILE="$ROOT/.cache/stage_hashes.json"
mkdir -p "$ROOT/.cache"

sha256_cmd() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum
  else
    shasum -a 256
  fi
}

echo "[1/4] Building simp-opt (fast profile)..."
cargo build --profile fast

if [[ -n "$ONLY" ]]; then
  echo "[2/4] Running targeted optimization: --only $ONLY"
  ./target/fast/simp-opt opt --only "$ONLY" --tamper
  exit 0
fi

if [[ "$STRICT" -eq 1 ]]; then
  echo "[2/4] Running unit tests and randomized differential fuzz suite..."
  cargo test --profile fast
  echo "[3/4] Running full 25-benchmark corpus + C CHECK_ALL + tamper checks..."
  ./target/fast/simp-opt opt --tamper --save benchmarks/latest.json
else
  echo "[2/4] Skipping unit/diff-fuzz tests in warm mode (use --strict)..."
  echo "[3/4] Running full 25-benchmark corpus + C CHECK_ALL..."
  ./target/fast/simp-opt opt --save benchmarks/latest.json
fi

echo "[4/4] Checking Lean 4 proofs & constructive axioms..."
if [[ -d "$HOME/.elan/bin" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

if ! command -v lake >/dev/null 2>&1; then
  if [[ "$STRICT" -eq 1 ]]; then
    echo "ERROR: 'lake' (Lean 4) not found. Install elan: https://github.com/leanprover/elan" >&2
    exit 1
  else
    echo "  [skip] 'lake' not found; skipping Lean 4 check in warm mode"
  fi
else
  LEAN_HASH="$(find "$ROOT/lean/SimplicityOpt" "$ROOT/lean/lakefile.lean" "$ROOT/lean/lean-toolchain" -type f \( -name '*.lean' -o -name 'lean-toolchain' \) | sort | xargs cat | sha256_cmd | awk '{print $1}')"
  PREV_HASH="$(python3 -c "import json,pathlib; p=pathlib.Path('$CACHE_FILE'); print(json.loads(p.read_text()).get('lean','') if p.exists() else '')")"
  if [[ "$STRICT" -eq 1 || "$LEAN_HASH" != "$PREV_HASH" ]]; then
    "$ROOT/scripts/check_lean.sh" "$ROOT/lean" --src-dir SimplicityOpt --audit-file SimplicityOpt/AxiomCheck.lean --constructive --strict-warnings --expected-count 32
    python3 -c "import json,pathlib; p=pathlib.Path('$CACHE_FILE'); d=json.loads(p.read_text()) if p.exists() else {}; d['lean']='$LEAN_HASH'; p.write_text(json.dumps(d,indent=2)+'\n')"
  else
    echo "  [cache hit] Lean 4 proofs unchanged ($LEAN_HASH)"
  fi
fi

if [[ "$STRICT" -eq 1 ]]; then
  echo "[hygiene] Running repository hygiene & Mermaid lint..."
  python3 "$ROOT/scripts/check_hygiene.py" "$ROOT" --check-mermaid --check-hype
fi

if [[ "$LOG" -eq 1 ]]; then
  python3 - <<'PY' "$ROOT/benchmarks/latest.json" "$ROOT/benchmarks/history.jsonl"
import datetime, json, pathlib, sys
rows = json.loads(pathlib.Path(sys.argv[1]).read_text())
summary = {
    "ts": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "count": len(rows),
    "benchmarks": {
        r["name"]: {
            "base_mwu": r["base"]["cost_mwu"],
            "opt_mwu": r["opt"]["cost_mwu"],
            "base_prog_b": r["base"]["prog_bytes"],
            "opt_prog_b": r["opt"]["prog_bytes"],
            "base_wu": r["base"]["tx_weight_wu"],
            "opt_wu": r["opt"]["tx_weight_wu"],
            "cells_opt": r["opt"]["total_cells"],
        }
        for r in rows
    },
}
with open(sys.argv[2], "a") as f:
    f.write(json.dumps(summary) + "\n")
print(f"[logged] appended snapshot to {sys.argv[2]}")
PY
fi

echo "[done] All gates passed!"
