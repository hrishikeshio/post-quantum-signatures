"""Reconstruct the cross-family summary from both sets of enumeration outputs."""

import json
from pathlib import Path

here = Path(__file__).resolve().parent
pors = json.loads((here / "results.json").read_bytes())
combined = json.loads((here / "combined.json").read_bytes())
seen = set()
for row in combined:
    mode, queries, cap = row["mode"], row["q"], row["cap"]
    key = mode, queries, cap
    assert key not in seen
    seen.add(key)
    power = queries.bit_length() - 1
    only = cap == "Gas only"
    gas_mode = "gas-only" if only else "gas-and-raw"
    candidate = pors[f"{power}-{gas_mode}"]["search"]["best"]
    names = ("bytes", "gas", "signer", "raw")
    possibilities = [(tuple(candidate[name] for name in names), "PORS+FP")]
    suffix = "-multi" if only and power == 16 else ""
    source = (
        here.parent
        / "split-fors-gas"
        / f"{'gas-' if only else ''}{mode}{power}{suffix}-exact.json"
    )
    for cell in json.loads(source.read_bytes())["exact_results"]:
        if cell["d"] >= 2 and cell.get("best"):
            winner = cell["best"]
            possibilities.append(
                (
                    (cell["byte_size"], winner["gas"], winner["signer"], winner["raw"]),
                    "FORS+C",
                )
            )
    best, family = min(possibilities)
    assert best == (
        row["bytes"],
        row["calibrated_gas"],
        row["signer_hashes"],
        row["verifier_hashes"],
    )
    assert family == row["family"]
assert len(seen) == 12
print("All twelve multi-layer comparisons match both families' records.")
