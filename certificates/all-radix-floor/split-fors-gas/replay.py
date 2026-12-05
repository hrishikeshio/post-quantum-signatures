"""Independently recalculate every selected exact FORS+C witness."""

import argparse
from functools import cache
import json
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
RISK = runpy.run_path(str(HERE.parent / "split-fors/replay.py"))


@cache
def words(radix, length, target):
    count = [1] + [0] * target
    for _ in range(length):
        following = [0] * (target + 1)
        window = 0
        for s in range(target + 1):
            window += count[s]
            if s >= radix:
                window -= count[s - radix]
            following[s] = window
        count = following
    return count[target]


def verify(cell, power, mode, raw_cap):
    h, d, k, a, z, B = (cell[key] for key in ("h", "d", "k", "a", "z", "byte_size"))
    best = cell["best"]
    assert d == len(best["layers"]) and h == sum(L[0] for L in best["layers"])
    nodes = (k - 1) * (a + 1)
    size = 32 + 4 * d + 16 * (h + nodes + sum(L[2] for L in best["layers"]))
    raw = 2 + h + nodes + 2 * d
    signer = (k - 1) * (3 * (1 << a) - 1) + 1 + 2 * (1 << z)
    for u, w, l, s in best["layers"]:
        assert u > 0 and w >= 2 and l > 0 and w**l >= 2**128
        raw += l * (w - 1) - s
        ways = words(w, l, s)
        assert ways > 0
        signer += (1 << u) * (l * w + 2) - 1 + (w**l + ways - 1) // ways
    numerator = 361175811518324500 + 1942041884816754 * (raw + 1)
    base, rest = divmod(numerator, 10**13)
    execution = base + int(2 * rest > 10**13 or (2 * rest == 10**13 and base % 2 == 1))
    gas = max(40 * size, 16 * size + execution)
    assert (size, gas, signer, raw) == (B, best["gas"], best["signer"], best["raw"])
    assert signer <= 10_000_000 and raw <= raw_cap and gas <= 189_168
    _, upper = RISK["interval"](1 << power, h, k if mode == "stock" else k - 1, a)
    scale = 1 if mode == "stock" else 1 << z
    assert upper <= RISK["SCALE"] * scale // 2**128


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path, nargs="+")
    args = parser.parse_args()
    for path in args.reports:
        data = json.loads(path.read_text())
        winners = [cell for cell in data["exact_results"] if "best" in cell]
        for cell in winners:
            verify(
                cell,
                data["power"],
                data["mode"],
                data.get("absolute_raw_envelope", 450),
            )
        print(f"{path.name}: {len(winners)} exact cell winners verified")


if __name__ == "__main__":
    main()
