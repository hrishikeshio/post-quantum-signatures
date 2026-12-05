#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
out=${1:?usage: run.sh output-directory}
mkdir -p "$out"
out=$(cd "$out" && pwd)
if [[ $out == "$here" ]]; then
    echo 'Choose a separate directory so regenerated results can be compared with the saved results.' >&2
    exit 2
fi
reports=()
for q in 16 20; do
    limit=2792
    if [[ $q == 20 ]]; then limit=2984; fi
    for mode in stock fixed effective; do
        python3 -B "$here/search.py" "$q" "$limit" "$mode" > "$out/$mode$q-inclusive.json"
        reports+=("$out/$mode$q-inclusive.json")
    done
    for mode in stock effective; do
        python3 -B "$here/search.py" "$q" "$((limit-1))" "$mode" > "$out/$mode$q.json"
        reports+=("$out/$mode$q.json")
    done
done
python3 -B - "$here" "${reports[@]}" <<'PY'
import json
from pathlib import Path
import sys

here = Path(sys.argv[1])
for item in map(Path, sys.argv[2:]):
    if json.loads(item.read_bytes()) != json.loads((here / item.name).read_bytes()):
        raise ValueError(f'Regenerated result differs: {item.name}')
print(f'{len(sys.argv)-2} regenerated reports match the saved results')
PY
python3 -B "$here/replay.py" "${reports[@]}"
