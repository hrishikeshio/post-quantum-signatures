#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "${1:?new output directory}")
release=$(realpath "${2:?Lean release directory}")
mathlib=$(realpath "${3:?Mathlib checkout}")
verifier=$(realpath "${4:?program verifier checkout}")
cpu=${PROOF_CPU:-0}
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$verifier" rev-parse HEAD)" = 5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
mkdir "$out"
mkdir "$out/tmp"
export PATH="$release/bin:$PATH" PYTHONDONTWRITEBYTECODE=1 TMPDIR="$out/tmp"
export PYTHONPATH="$verifier/lean:$verifier/scripts"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
cd "$mathlib"
libraries=$(lake env printenv LEAN_PATH)
for name in FullWordPors ModelBridge; do
    LEAN_PATH="$out:$libraries" taskset -c "$cpu" lean --root="$here" --trust=0 -j1 -s 65536 \
        -o "$out/$name.olean" "$here/$name.lean"
done
python3 "$here/render.py" prepare "$out"
echo "47f2a927c292b3610337cb6336a80031e0f0fca17873d39cae8976c6b5ce5838  $out/artifact.json" | sha256sum -c -
LEAN_PATH="$out:$libraries" taskset -c "$cpu" lean --root="$out" --trust=0 -j1 -s 65536 \
    -o "$out/Candidate.olean" "$out/Candidate.lean"
mapfile -t targets < "$out/targets"
LEAN_PATH="$out:$libraries" taskset -c "$cpu" leanexport Candidate -- "${targets[@]}" > "$out/candidate.ndjson"
LEAN_PATH="$libraries" taskset -c "$cpu" lean --run "$verifier/lean/full_lean/ExportBaseline.lean" \
    "$out/plan.json" > "$out/baseline.ndjson"
python3 "$here/render.py" check "$out"
taskset -c "$cpu" python3 "$here/standalone_kernels.py" "$out/candidate.ndjson" "$out/kernels" \
    --toolchain "$release" --candidate-sha256 a9f2868489c6ca7f701e7828389edf468d77485238660409fc4458630dcbaabc \
    --source "$out/Candidate.lean" --address-space-gib 16 --timeout 1800 --con-workers 1
