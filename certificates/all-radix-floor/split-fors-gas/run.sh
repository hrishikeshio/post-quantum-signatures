#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
out=${1:?usage: run.sh new-output-directory}
mkdir -p "$out"
out=$(cd "$out" && pwd)
if [[ $out == "$here" ]]; then
    echo 'Choose a separate output directory.' >&2
    exit 2
fi
reports=()
exact=()
for mode in stock fixed effective; do
    for q in 16 20; do
        python3 -B "$here/screen.py" "$q" "$mode" > "$out/$mode$q.json"
        python3 -B "$here/exact.py" "$out/$mode$q.json" > "$out/$mode$q-exact.json"
        python3 -B "$here/gas_only.py" "$q" "$mode" > "$out/gas-$mode$q.json"
        python3 -B "$here/exact.py" "$out/gas-$mode$q.json" > "$out/gas-$mode$q-exact.json"
        reports+=("$out/$mode$q.json" "$out/gas-$mode$q.json")
        exact+=("$out/$mode$q-exact.json" "$out/gas-$mode$q-exact.json")
    done
    python3 -B "$here/gas_only.py" 16 "$mode" --ceiling 2984 > "$out/gas-${mode}16-multi.json"
    python3 -B "$here/exact.py" "$out/gas-${mode}16-multi.json" > "$out/gas-${mode}16-multi-exact.json"
    reports+=("$out/gas-${mode}16-multi.json")
    exact+=("$out/gas-${mode}16-multi-exact.json")
done
python3 -B - "$here" "${reports[@]}" "${exact[@]}" <<'PY'
from pathlib import Path
import json
import sys

reference = Path(sys.argv[1])
for path in map(Path, sys.argv[2:]):
    if json.loads(path.read_bytes()) != json.loads((reference / path.name).read_bytes()):
        raise ValueError(f'Regenerated result differs: {path.name}')
print(f'{len(sys.argv)-2} regenerated reports match the saved results')
PY
python3 -B "$here/replay.py" "${exact[@]}"
