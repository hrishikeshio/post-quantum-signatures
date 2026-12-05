#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cache=${STOCK_CACHE:?STOCK_CACHE must contain toolchain and mathlib}
out=${STOCK_OUTPUT:-"$cache/output/stock-gas-unified"}
joint=${STOCK_JOINT:-"$cache/output/stock-joint-transfer"}
single=${STOCK_SINGLE:-"$cache/output/stock-fors-single"}
verifier=${STOCK_VERIFIER:?path to pinned protocol checkout}
certs=${STOCK_CERTIFICATES:-"$here/.."}
cpu=${STOCK_CPU:-4}
export PATH="$cache/toolchain/bin:$PATH" PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$verifier/lean:$verifier/scripts"
ulimit -c 0
ulimit -v 25165824
cd "$cache/mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$verifier" rev-parse HEAD)" = 5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
sha256sum "$here/StockGasMinima.lean" "$here/RawBudget.lean"     "$certs/stock-joint-transfer/StockGasTransfer.lean" "$certs/stock-joint-transfer/StockKOne.lean"     "$certs/stock-joint-transfer/StockJoint.lean" "$certs/stock-fors-single/StockFors.lean"     "$certs/gas-only/GasOnlyMinima.lean" "$certs/global/Global.lean"     "$certs/single-tree/SingleMinima.lean" > "$out/sources.sha256"
python3 - "$here/source-pins.json" "$out/sources.sha256" <<'PY'
import json
from pathlib import Path
import sys
pins, actual = map(Path, sys.argv[1:])
found = {}
for line in actual.read_text().splitlines():
    digest, filename = line.split(maxsplit=1)
    found[Path(filename).name] = digest
if found != json.loads(pins.read_text()):
    raise SystemExit("Unified source set does not match its pins")
PY
cmp "$here/RawBudget.lean" "$out/RawBudget.lean"
mathlib_path=$(lake env printenv LEAN_PATH)
foundation_names=$(python3 -c 'from verify_full_lean import PRIMITIVES, ALLOWED_AXIOMS; print(*PRIMITIVES, *ALLOWED_AXIOMS,sep=chr(10))')
mapfile -t foundations <<< "$foundation_names"
LEAN_PATH="$out:$joint:$single:$mathlib_path" taskset -c "$cpu"     leanexport StockGasMinima -- StockGasMinima.results "${foundations[@]}" > "$out/candidate.ndjson"
sha256sum "$out/candidate.ndjson" | tee "$out/candidate.sha256"
taskset -c "$cpu" python3 "$here/audit.py" "$out" "$verifier"
read -r digest _ < "$out/candidate.sha256"
taskset -c "$cpu" python3 "$here/standalone_kernels.py" "$out/candidate.ndjson" "$out/kernels"     --toolchain "$cache/toolchain" --source "$here/StockGasMinima.lean" --candidate-sha256 "$digest"     --address-space-gib 24 --timeout 7200 --con-workers 1
