#!/usr/bin/env bash
set -euo pipefail
directory=$(cd "$(dirname "$0")" && pwd)
protocol=$(cd "${1:?supply the pinned pnp.fun checkout}" && pwd)
track=$(cd "${2:?supply the track main checkout}" && pwd)
research=$(cd "${3:?supply a track research checkout containing PR 134}" && pwd)
revision=5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
policy=735cd5c67fbc660ca8dab7589222d409c8bc805662612eff10a0ab96309e6ed6
pin=dd5722d396c04bdce0f482559fa1f913f6fedd93002ec1c471fe5e00dc135536
prior="$research/research/artifacts/pors-fp-query-frontier.json"
test "$(git -C "$protocol" rev-parse HEAD)" = "$revision"
test "$(sha256sum "$prior" | cut -d' ' -f1)" = "$pin"
export TRUSTED_LEAN_IMAGE
TRUSTED_LEAN_IMAGE=${TRUSTED_LEAN_IMAGE:-$(docker image inspect open-math-full-lean --format '{{.Id}}')}
temporary=$(mktemp -d)
trap 'rm -f "$temporary/manifest.json"; rmdir "$temporary"' EXIT
python3 - "$prior" "$pin" "$temporary/manifest.json" <<'PY'
import json
import sys
from pathlib import Path
path, pin, output = sys.argv[1:]
dependency = dict(id="pr-134-ce9a6d1de2a9-45c3ef4c8966", bundle_hash=pin, artifact_hash=pin, path=path)
Path(output).write_text(json.dumps(dict(version=1, artifacts=[dependency]), indent=2) + "\n")
PY
for name in single cdf fors radix lower witness; do
  options=()
  if [[ "$name" == witness ]]; then
    options+=(--dependencies "$temporary/manifest.json")
  fi
  python3 -B "$protocol/scripts/verify_open.py" --bundle "$directory/$name.json" "${options[@]}" \
    --policy "$track/.open-math/open-policy.json" --policy-hash "$policy" \
    --repository MuncleUscles/post-quantum-signatures --head "$(git -C "$track" rev-parse HEAD)" \
    --base "$(git -C "$research" rev-parse HEAD)" --protocol-commit "$revision" | \
    python3 -c 'import json, sys; r=json.load(sys.stdin); print(r["result"], r.get("full_kernel", {}).get("checker_set") or r, flush=True); sys.exit(r["result"] != "pass")'
done
