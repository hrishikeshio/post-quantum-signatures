#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
out=$(realpath -m "${1:?output directory}")
toolchain=$(realpath "${2:?Lean release directory}")
mathlib=$(realpath "${3:?pinned Mathlib checkout}")
joint=$(realpath "${4:?stock-joint-transfer export directory}")
single=$(realpath "${5:-$joint}")
mkdir -p "$out"
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test -r "$joint/StockAllK.olean"
export PATH="$toolchain/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
cd "$mathlib"
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$joint:$single:$mathlib_path"
{
    lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
    sha256sum "$here/StockExtraGrind.lean" "$toolchain/bin/lean" "$joint/StockAllK.olean"
    /usr/bin/time -f 'elapsed_seconds=%e peak_rss_kib=%M exit=%x' \
      lean --trust=0 -j1 --root="$here" -o "$out/StockExtraGrind.olean" "$here/StockExtraGrind.lean"
} 2>&1 | tee "$out/lean.log"
