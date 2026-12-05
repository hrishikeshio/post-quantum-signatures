#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mode=${1:?usage: replay.sh compile|export|audit|kernels output lean-root mathlib verifier}
out=$(realpath -m "${2:?output directory}")
release=$(realpath "${3:?Lean release directory}")
mathlib=$(realpath "${4:?Mathlib checkout}")
verifier=$(realpath "${5:?protocol checkout}")
certs=$(realpath "${RISK_CERTIFICATES:-$here/..}")
cpu=${RISK_CPU:-0}
archive=${RISK_ARCHIVE:-$release/../lean-4.36.0-linux.tar.zst}
mkdir -p "$out/tmp"
export PATH="$release/bin:$PATH" PYTHONDONTWRITEBYTECODE=1 TMPDIR="$out/tmp"
export PYTHONPATH="$verifier/lean:$verifier/scripts"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$verifier" rev-parse HEAD)" = 5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  $archive" | sha256sum -c
cd "$mathlib"
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
sources=(
  "$certs/gas-only/GasOnlyMinima.lean" "$certs/global/Global.lean"
  "$certs/single-tree/SingleMinima.lean" "$certs/stock-fors-single/StockFors.lean"
  "$certs/stock-joint-transfer/StockJoint.lean" "$certs/stock-joint-transfer/StockKOne.lean"
  "$here/RiskAtlas.lean" "$here/WordTable.lean" "$here/Affine.lean" "$here/Coverage.lean"
  "$here/CornerCore.lean" "$here/Cone.lean" "$here/CornerTable.lean" "$here/CornerProof.lean"
  "$here/Geometry.lean" "$here/SplitForsLower.lean"
)
case "$mode" in
  compile)
    sha256sum "${sources[@]}" > "$out/sources.sha256"
    export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
    for source in "${sources[@]}"; do
        name=$(basename "$source" .lean)
        taskset -c "$cpu" lean --trust=0 -j1 --root="$(dirname "$source")" \
            -o "$out/$name.olean" "$source" 2>&1 | tee "$out/$name.log"
    done
    sha256sum -c "$out/sources.sha256"
    ;;
  export)
    sha256sum -c "$out/sources.sha256"
    export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
    foundations=$(python3 -c 'from verify_full_lean import PRIMITIVES, ALLOWED_AXIOMS; print(*PRIMITIVES, *ALLOWED_AXIOMS, sep=chr(10))')
    mapfile -t names <<< "$foundations"
    taskset -c "$cpu" leanexport SplitForsLower -- SplitForsLower.exclusion "${names[@]}" > "$out/candidate.ndjson"
    sha256sum "$out/candidate.ndjson" | tee "$out/candidate.sha256"
    ;;
  audit)
    sha256sum -c "$out/sources.sha256" "$out/candidate.sha256"
    taskset -c "$cpu" python3 "$here/export-audit.py" "$out" "$verifier" "${sources[@]}"
    ;;
  kernels)
    sha256sum -c "$out/candidate.sha256"
    read -r digest _ < "$out/candidate.sha256"
    exec taskset -c "$cpu" python3 "$here/standalone_kernels.py" "$out/candidate.ndjson" "$out/kernels" \
        --toolchain "$release" --source "$here/SplitForsLower.lean" \
        --candidate-sha256 "$digest" --address-space-gib 24 --timeout 7200 --con-workers 1
    ;;
  *) echo "Unknown stage: $mode" >&2; exit 2;;
esac
