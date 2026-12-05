#!/usr/bin/env bash
set -euo pipefail
directory=$(cd "$(dirname "$0")" && pwd)
protocol=$(cd "${1:?supply the pinned pnp.fun checkout}" && pwd)
config=$(cd "${2:?supply the track configuration checkout}" && pwd)
research=$(cd "${3:?supply the research checkout}" && pwd)
revision=5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
policy=735cd5c67fbc660ca8dab7589222d409c8bc805662612eff10a0ab96309e6ed6
test "$(git -C "$protocol" rev-parse HEAD)" = "$revision"
export TRUSTED_LEAN_IMAGE
TRUSTED_LEAN_IMAGE=${TRUSTED_LEAN_IMAGE:-$(docker image inspect open-math-full-lean --format '{{.Id}}')}
for artifact in "$directory"/{fors,pors,headline}/*.json; do
  case "$artifact" in *-report.json) continue ;; esac
  python3 -B "$protocol/scripts/verify_full_lean.py" "$artifact" \
    --policy "$config/.open-math/open-policy.json" --policy-hash "$policy" \
    --head "$(git -C "$research" rev-parse HEAD)" --base "$(git -C "$research" rev-parse HEAD)" \
    --protocol-commit "$revision" --repository MuncleUscles/post-quantum-signatures |
  python3 -c 'import json,sys; r=json.load(sys.stdin); print(r["result"], r.get("bundle_hash") or r); sys.exit(r["result"] != "pass")'
done
