#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
out=$(realpath -m "${1:?output directory}")
release=$(realpath "${2:?official Lean release directory}")
mathlib=$(realpath "${3:?pinned Mathlib checkout}")
verifier=$(realpath "${4:?pinned verifier checkout}")
cpu=${PORS_CPU:-3}
mkdir "$out"
mkdir "$out/tmp"
export PATH="$release/bin:$PATH" PYTHONDONTWRITEBYTECODE=1 TMPDIR="$out/tmp"
export PYTHONPATH="$verifier/lean:$verifier/scripts"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
ulimit -c 0
printf '0\n' > /proc/self/coredump_filter
archive=${PORS_ARCHIVE:-"$release/../lean-4.36.0-linux.tar.zst"}
echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  $archive" | sha256sum -c
test "$(git -C "$verifier" rev-parse HEAD)" = 5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
(cd "$here"; sha256sum -c SHA256SUMS)
taskset -c "$cpu" python3 "$here/render_fast.py" prepare "$out"
cmp "$here/artifact.json" "$out/artifact.json"
cd "$mathlib"
mathlib_path=$(taskset -c "$cpu" lake env printenv LEAN_PATH)
for module in FullWordPors Geometry16Shared; do
  LEAN_PATH="$out:$mathlib_path" taskset -c "$cpu" lean --root="$here" --trust=0 -j1 -s 65536 \
    -o "$out/$module.olean" "$here/$module.lean" 2>&1 | tee "$out/$module.log"
done
LEAN_PATH="$out:$mathlib_path" taskset -c "$cpu" lean --root="$out" --trust=0 -j1 -s 65536 \
  -o "$out/Candidate.olean" "$out/Candidate.lean" 2>&1 | tee "$out/build.log"
LEAN_PATH="$out:$mathlib_path" taskset -c "$cpu" lean --root="$here" --trust=0 -j1 -s 65536 \
  -o "$out/SharedBothFast.olean" "$here/SharedBothFast.lean" 2>&1 | tee "$out/SharedBothFast.log"
mapfile -t targets < "$out/targets"
LEAN_PATH="$out:$mathlib_path" taskset -c "$cpu" leanexport Candidate -- "${targets[@]}" > "$out/candidate.ndjson"
LEAN_PATH="$mathlib_path" taskset -c "$cpu" lean --run "$verifier/lean/full_lean/ExportBaseline.lean" \
  "$out/plan.json" > "$out/baseline.ndjson"
taskset -c "$cpu" python3 "$here/render_fast.py" check "$out"
taskset -c "$cpu" python3 "$here/standalone_kernels.py" "$out/candidate.ndjson" "$out/kernels" \
  --toolchain "$release" \
  --candidate-sha256 3a49ef8bfe12e0a223bde3179cbac1c2f7698a57d9d89ffd9a0139e0c8471226 \
  --source "$out/Candidate.lean" --address-space-gib 16 --timeout 1800 --con-workers 1
