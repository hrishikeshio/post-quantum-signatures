#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cache=${STOCK_CACHE:-/mnt/d/CodexTaskCache/ethtosolve-20261205/lean-fallback}
out=${STOCK_OUTPUT:-"$cache/output/stock-gas-unified"}
joint=${STOCK_JOINT:-"$cache/output/stock-joint-transfer"}
single=${STOCK_SINGLE:-"$cache/output/stock-fors-single"}
cpu=${STOCK_CPU:-4}
mkdir -p "$out"
export PATH="$cache/toolchain/bin:$PATH"
cd "$cache/mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export LEAN_PATH="$out:$joint:$single:$(lake env printenv LEAN_PATH)"
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
ulimit -c 0
ulimit -v 25165824
if [[ ${1:-all} != joint ]]; then
    echo "e5878551155642abb522e084168fb4f0a0608bc589dfd72524fc979fe83f4ad7  $here/RawBudget.lean" | sha256sum -c
    cp "$here/RawBudget.lean" "$out/RawBudget.lean"
    taskset -c "$cpu" lean --trust=0 -j1 --root="$out" -o "$out/RawBudget.olean" \
        "$out/RawBudget.lean" 2>&1 | tee "$out/raw.log"
fi
if [[ ${1:-all} != raw ]]; then
    taskset -c "$cpu" lean --trust=0 -j1 --root="$here" -o "$out/StockGasMinima.olean" \
        "$here/StockGasMinima.lean" 2>&1 | tee "$out/joint.log"
fi
