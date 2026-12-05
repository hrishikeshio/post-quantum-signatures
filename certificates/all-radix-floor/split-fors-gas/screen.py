"""Screen gas-capped nonuniform FORS+C at inclusive comparison sizes."""

import argparse
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
SPLIT = runpy.run_path(str(HERE.parent / "split-fors/search.py"))
PORS, STOCK = SPLIT["PORS"], SPLIT["STOCK"]
CAP = 189168


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("power", type=int, choices=(16, 20))
    parser.add_argument("mode", choices=("stock", "fixed", "effective"))
    args = parser.parse_args()
    ceiling = {16: 3016, 20: 3288}[args.power]
    minimum_excess = PORS["E_MIN"]
    for length in range(PORS["MAX_LENGTH"] + 1, (ceiling - 32) // 16 + 1):
        minimum_excess[length] = PORS["min_excess"](length)
    # These extra lengths cannot reduce the existing tree-height lower-work bound.
    assert (
        min(l * 2 + 2 for l in range(PORS["MAX_LENGTH"] + 1, (ceiling - 32) // 16 + 1))
        >= PORS["LEAF"]
    )
    raw = SPLIT["screen"](args.power, ceiling, args.mode)
    remaining = []
    excluded = 0
    relax = PORS["relax"]
    for row in raw["residual"]:
        h, d, k, a, limit, rcap, budget = (
            row[key] for key in ("h", "d", "k", "a", "lmax", "raw", "budget")
        )
        for total in range(d * PORS["FIRST_LENGTH"], limit + 1):
            size = 32 + 4 * d + 16 * (h + (k - 1) * (a + 1) + total)
            cap = min(
                rcap,
                STOCK["max_hashes"](CAP, size)
                - 1
                - (2 + h + (k - 1) * (a + 1) + 2 * d),
            )
            if cap < 0 or any(
                relax(d, h, total, t) > budget + t * cap
                for t in (0, 5000, 20000, 80000, 300000)
            ):
                excluded += 1
                continue
            remaining.append(
                dict(row, total_length=total, byte_size=size, gas_raw_deficit_limit=cap)
            )
    print(
        json.dumps(
            dict(raw, gas_grid_exclusions=excluded, gas_residual=remaining), indent=2
        )
    )


if __name__ == "__main__":
    main()
