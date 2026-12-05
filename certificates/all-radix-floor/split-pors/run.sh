#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B search.py 16 2792 > screen16.json
python3 -B search.py 20 2984 > screen20.json
python3 -B search.py 20 2984 --include-fixed > full-screen20.json
python3 -B exact.py screen16.json > exact16.json
python3 -B exact.py screen20.json > exact20.json
python3 -B exact.py full-screen20.json > full-exact20.json
python3 -B replay.py > witnesses.json
