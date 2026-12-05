#!/usr/bin/env bash
# Compile the nine parameter choices against the public mixed-layer model.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
release=$(realpath "${1:?path to the pinned Lean release}")
mathlib=$(realpath "${2:?path to the pinned Mathlib checkout}")
modules=$(realpath "${3:?path to the rebuilt split-universal oleans}")
out=${4:?output directory}
mkdir -p "$out"
out=$(realpath "$out")
export PATH="$release/bin:$PATH"
cd "$mathlib"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
test -s "$modules/MixedAttainment.olean"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export LEAN_PATH="$modules:$(lake env printenv LEAN_PATH)"
lean --trust=0 -j1 -s 65536 --root="$here" -o "$out/Frontier.olean" "$here/Frontier.lean" \
    2>&1 | tee "$out/Frontier.log"
lean --trust=0 -j1 -s 65536 --root="$here" -o "$out/RetryBridge.olean" "$here/RetryBridge.lean" \
    2>&1 | tee "$out/RetryBridge.log"
