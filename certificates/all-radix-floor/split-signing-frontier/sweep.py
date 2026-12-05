"""Find the signing-work / verifier-gas tradeoffs at the proven mixed byte floors."""

from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("power", type=int, choices=(16, 20))
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = args.source.resolve()
    sys.path.insert(0, str(source))
    from exact import witnesses
    from replay import replay

    screen_path = source / (
        "screen16.json" if args.power == 16 else "full-screen20.json"
    )
    prior_file = source / ("exact16.json" if args.power == 16 else "full-exact20.json")
    screen = json.loads(screen_path.read_bytes())
    prior = json.loads(prior_file.read_bytes())
    assert screen["logq"] == args.power and len(screen["rows"]) == len(prior["results"])
    rows = []
    for band, expected in zip(screen["rows"], prior["results"]):
        scans, feasible = witnesses(args.power, band)
        assert (
            expected["row"] == band
            and expected["scans"] == scans
            and expected["feasible"] == len(feasible)
        )
        assert all(
            row["bytes"] == screen["ceiling"] and row["secure_upper"]
            for row in feasible
        )
        rows.extend(feasible)

    # First retain the cheapest signing work at each gas cost, then remove
    # choices already dominated by one using less gas and no more signing work.
    groups = {}
    for row in rows:
        groups.setdefault(row["source_gas"], []).append(row)
    best_signer = None
    frontier = []
    for gas, group in sorted(groups.items()):
        row = min(group, key=lambda v: (v["signer"], v["layer1"], v["layer2"]))
        if best_signer is not None and row["signer"] >= best_signer:
            continue
        best_signer = row["signer"]
        checked = replay(args.power, row["k"], row["a"], (row["layer1"], row["layer2"]))
        assert all(
            checked[k] == row[k]
            for k in ("signer", "source_gas", "raw", "ops", "bytes", "m")
        )
        frontier.append(checked)

    report = {
        "query_exponent": args.power,
        "signature_bytes": screen["ceiling"],
        "screen_sha256": hashlib.sha256(screen_path.read_bytes()).hexdigest(),
        "bands_checked": len(screen["rows"]),
        "passing_enumerator_rows": len(rows),
        "passing_cutoffs": dict(sorted(Counter(row["m"] for row in rows).items())),
        "minimum_raw_hashes": min(row["raw"] for row in rows),
        "frontier": frontier,
    }
    args.output.write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf8", newline="\n"
    )
    print(f"2^{args.power}: {len(rows)} passing rows at {screen['ceiling']} bytes")
    for row in frontier:
        print(row["source_gas"], row["signer"], row["raw"])


if __name__ == "__main__":
    main()
