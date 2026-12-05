#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
out=$(realpath -m "${1:?provide a build directory}")
toolchain=$(realpath "${2:?provide the Lean 4.36.0 release directory}")
mathlib=$(realpath "${3:?provide the pinned Mathlib checkout}")
gas="$here/../gas-only/GasOnlyMinima.lean"
mkdir -p "$out"
export PATH="$toolchain/bin:$PATH"
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
echo "be17111faf6715ab4840481e371d446a0e56dd9151b0bf88263709bca68227da  $gas" | sha256sum -c
cd "$mathlib"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean -j1 --trust=0 --root="$(dirname "$gas")" -o "$out/GasOnlyMinima.olean" "$gas"
lean -j1 --trust=0 --root="$here" -o "$out/SplitShape.olean" "$here/SplitShape.lean"
