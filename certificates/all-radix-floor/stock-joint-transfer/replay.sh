#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mode=${1:?usage: replay.sh export\|audit\|kernels\|gas16 output lean-root mathlib verifier}
out=$(realpath -m "${2:?output directory}")
toolchain=$(realpath "${3:?Lean release directory}")
mathlib=$(realpath "${4:?Mathlib checkout}")
verifier=$(realpath "${5:?verifier checkout}")
certs=$(realpath "${STOCK_CERTIFICATES:-$here/..}")
cpu=${STOCK_CPU:-4}
archive=${STOCK_ARCHIVE:-$toolchain/../lean-4.36.0-linux.tar.zst}
mkdir -p "$out/tmp"
export TMPDIR="$out/tmp" PATH="$toolchain/bin:$PATH" PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$verifier/lean:$verifier/scripts"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
test "$(git -C "$mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(git -C "$verifier" rev-parse HEAD)" = 5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  $archive" | sha256sum -c
cd "$mathlib"
lean --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9

case "$mode" in
    export)
        files=("$certs/global/Global.lean" "$certs/single-tree/SingleMinima.lean"
               "$certs/gas-only/GasOnlyMinima.lean" "$certs/stock-fors-single/StockFors.lean"
               "$here/StockJoint.lean" "$here/StockKOne.lean" "$here/StockAllK.lean")
        sha256sum "${files[@]}" | tee "$out/sources.sha256"
        mathlib_path=$(lake env printenv LEAN_PATH)
        for input in "${files[@]}"; do
            module=$(basename "$input" .lean)
            LEAN_PATH="$out:$mathlib_path" taskset -c "$cpu" lean --root="$(dirname "$input")" --trust=0 -j1 \
                -o "$out/$module.olean" "$input" 2>&1 | tee "$out/$module.log"
        done
        sha256sum -c "$out/sources.sha256"
        mapfile -t foundations < <(python3 -c 'from verify_full_lean import PRIMITIVES, ALLOWED_AXIOMS; print(*PRIMITIVES, *ALLOWED_AXIOMS, sep="\n")')
        LEAN_PATH="$out:$mathlib_path" taskset -c "$cpu" leanexport StockAllK -- \
            StockAllK.results "${foundations[@]}" > "$out/candidate.ndjson"
        sha256sum "$out/candidate.ndjson" | tee "$out/candidate.sha256"
        ;;
    audit)
        sha256sum -c "$out/candidate.sha256"
        python3 "$here/audit.py" "$out" "$verifier"
        ;;
    kernels)
        read -r candidate_sha _ < "$out/candidate.sha256"
        exec taskset -c "$cpu" python3 "$here/standalone_kernels.py" "$out/candidate.ndjson" "$out/kernels" \
            --toolchain "$toolchain" --candidate-sha256 "$candidate_sha" --source "$here/StockAllK.lean" \
            --address-space-gib 24 --timeout 7200 --con-workers 1
        ;;
    gas16)
        sha256sum -c "$out/sources.sha256"
        mathlib_path=$(lake env printenv LEAN_PATH)
        LEAN_PATH="$out:$mathlib_path" taskset -c "$cpu" lean --root="$here" --trust=0 -j1 \
            -o "$out/StockGasTransfer.olean" "$here/StockGasTransfer.lean" 2>&1 | tee "$out/StockGasTransfer.log"
        ;;
    *) echo "Unknown stage: $mode" >&2; exit 2;;
esac
