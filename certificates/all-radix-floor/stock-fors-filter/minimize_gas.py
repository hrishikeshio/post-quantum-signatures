"""Find minimum study gas under the stock FORS risk test using byte-search feasibility."""
import argparse
import json
from pathlib import Path

from fractions import Fraction

from search import LOCAL_STUDY, Limits, search, verify_sources
from verify import positive_risk_interval


def gas_search(power, single):
    def feasible(limit):
        # Every admissible positive-byte signature consumes at least 40 gas per byte.
        return search(power, Limits(raw=None, gas=limit), single=single, ceiling=limit // 40)[0]

    initial = {16: 135_191, 20: 170_987}[power]
    winner = feasible(initial)
    if winner is None:
        raise ValueError(f"Initial {initial}-gas bound needs a feasible signature")
    high, low = winner["gas"], 0
    checks = [{"limit": initial, "witness_gas": high}]
    while high - low > 1:
        # The nearest-neighbor check finishes early when the incumbent is already optimal.
        limit = high - 1 if len(checks) == 1 else (high + low) // 2
        found = feasible(limit)
        checks.append({"limit": limit, "witness_gas": found["gas"] if found else None})
        if found is None:
            low = limit
        else:
            high, winner = found["gas"], found
    assert high == low + 1 and winner["gas"] == high
    assert feasible(high - 1) is None
    risk_low, risk_high = positive_risk_interval(1 << power, winner["h"], winner["k"], winner["a"])
    stored = winner["vanilla_risk_interval"]
    assert risk_high <= 1 << (512 - 128)
    assert Fraction(risk_low, 1 << 512) <= Fraction(stored["upper"], 1 << stored["bits"])
    assert Fraction(stored["lower"], 1 << stored["bits"]) <= Fraction(risk_high, 1 << 512)
    return {"queries": 1 << power, "layers": "one" if single else "any",
            "minimum_gas": high, "infeasible_at": low, "winner": winner,
            "also_with_450_hash_cap": winner["raw"] <= 450, "checks": checks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--study-dir", type=Path, default=LOCAL_STUDY)
    args = parser.parse_args()
    verify_sources(args.study_dir)
    rows = []
    for power in (16, 20):
        for single in (False, True):
            row = gas_search(power, single)
            rows.append(row)
            print(row["queries"], row["layers"], row["minimum_gas"], row["winner"]["bytes"], flush=True)
    if args.output:
        args.output.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf8", newline="\n")
