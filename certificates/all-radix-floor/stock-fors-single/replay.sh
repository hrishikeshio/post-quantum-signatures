#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mode=${1:?usage: replay.sh export\|baseline\|kernels dependency.lean lean-root mathlib verifier output-directory}
dep=$(realpath "${2:?path to GasOnlyMinima.lean}")
toolchain=$(realpath "${3:?pinned Lean release directory}")
mathlib=$(realpath "${4:?pinned Mathlib directory}")
verifier=$(realpath "${5:?pinned verifier directory}")
output=$(realpath -m "${6:?output directory}")
cpu=${STOCK_FORS_CPU:-4}
archive_sha=2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb
lean_revision=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
mathlib_revision=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
protocol_revision=5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
dep_sha=be17111faf6715ab4840481e371d446a0e56dd9151b0bf88263709bca68227da

mkdir -p "$output/tmp"
export TMPDIR="$output/tmp"
export PATH="$toolchain/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$verifier/lean:$verifier/scripts"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
test "$(git -C "$mathlib" rev-parse HEAD)" = "$mathlib_revision"
test "$(git -C "$verifier" rev-parse HEAD)" = "$protocol_revision"
lean --version | grep -F "$lean_revision"
echo "$dep_sha  $dep" | sha256sum -c
cd "$mathlib"

case "$mode" in
    export)
        sha256sum "$here/StockFors.lean" "$dep" | tee "$output/sources.sha256"
        taskset -c "$cpu" lake env lean --root="$(dirname "$dep")" --trust=0 -j1 \
            -o "$output/GasOnlyMinima.olean" "$dep" > "$output/dependency.log" 2>&1
        mathlib_path=$(lake env printenv LEAN_PATH)
        LEAN_PATH="$output:$mathlib_path" taskset -c "$cpu" lean --root="$here" --trust=0 -j1 \
            -o "$output/StockFors.olean" "$here/StockFors.lean" 2>&1 | tee "$output/compile.log"
        sha256sum -c "$output/sources.sha256"
        mapfile -t foundations < <(python3 -c 'from verify_full_lean import PRIMITIVES, ALLOWED_AXIOMS; print(*PRIMITIVES, *ALLOWED_AXIOMS, sep="\n")')
        LEAN_PATH="$output:$mathlib_path" taskset -c "$cpu" leanexport StockFors -- \
            StockFors.results "${foundations[@]}" > "$output/candidate.ndjson"
        sha256sum "$output/candidate.ndjson" | tee "$output/candidate.sha256"
        ;;
    baseline)
        sha256sum -c "$output/sources.sha256"
        sha256sum -c "$output/candidate.sha256"
        python3 "$here/evidence.py" plan "$dep" "$output"
        lake env lean --run "$verifier/lean/full_lean/ExportBaseline.lean" \
            "$output/baseline-plan.json" > "$output/baseline.ndjson"
        python3 "$here/evidence.py" audit "$dep" "$output"
        ;;
    kernels)
        sha256sum -c "$output/sources.sha256"
        sha256sum -c "$output/candidate.sha256"
        read -r candidate_sha _ < "$output/candidate.sha256"
        archive=${STOCK_FORS_ARCHIVE:-$toolchain/../lean-4.36.0-linux.tar.zst}
        test "$(sha256sum "$archive" | cut -d' ' -f1)" = "$archive_sha"
        cp "$here/standalone_kernels.py" "$output/one-worker-runner.py"
        exec taskset -c "$cpu" python3 -B "$output/one-worker-runner.py" \
            "$output/candidate.ndjson" "$output/kernels" --toolchain "$toolchain" \
            --candidate-sha256 "$candidate_sha" --source "$here/StockFors.lean" \
            --address-space-gib 24 --timeout 7200 --con-workers 1
        ;;
    *) echo "Unknown stage: $mode" >&2; exit 2;;
esac
