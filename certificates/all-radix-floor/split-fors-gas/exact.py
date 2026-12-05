"""Join exact nonuniform FORS+C layer costs for surviving two-layer cells."""

import argparse
from functools import cache
import json
import os
from pathlib import Path
import runpy
import sys


HERE = Path(__file__).resolve().parent
helper = HERE.parent / "split-pors/search.py"
if not helper.is_file():
    helper = HERE.parent / "split-global/search.py"
helper = Path(os.environ.get("SPLIT_PORS_SEARCH", str(helper))).resolve()
sys.path.insert(0, str(helper.parent))
from search import W, V

EXACT = runpy.run_path(str(helper.with_name("exact.py")))
layers, execution = EXACT["layers"], EXACT["rounded_execution"]


@cache
def frontier(u, l, raw, budget):
    choices = {}
    for work, excess, radix in layers(u, l, raw, budget):
        choices.setdefault(excess, (work, radix))
    best = budget + 1
    answer = []
    for excess, (work, radix) in sorted(choices.items()):
        if work < best:
            answer.append((excess, work, radix))
            best = work
    return answer


def solve(row, raw_cap):
    h, d, k, a, z, total, size, limit, budget = (
        row[key]
        for key in (
            "h",
            "d",
            "k",
            "a",
            "z",
            "total_length",
            "byte_size",
            "gas_raw_deficit_limit",
            "budget",
        )
    )
    if d != 2:
        raise ValueError(f"Unsupported residual depth: {d}")
    base_raw = 2 + h + (k - 1) * (a + 1) + 2 * d
    best = None
    tested = 0
    for u in range(1, h // 2 + 1):
        v = h - u
        for l in range(1, total):
            m = total - l
            if u == v and l > m:
                break
            first_min = (
                (1 << u) * (l * EXACT["wmin"](l, "full") + 2)
                - 1
                + EXACT["wmin"](l, "full")
            )
            second_min = (
                (1 << v) * (m * EXACT["wmin"](m, "full") + 2)
                - 1
                + EXACT["wmin"](m, "full")
            )
            if first_min + second_min > budget:
                continue
            left = frontier(u, l, limit, budget - second_min)
            right = frontier(v, m, limit, budget - first_min)
            tested += 1
            for e1, work1, w1 in left:
                for e2, work2, w2 in right:
                    raw = base_raw + e1 + e2
                    if e1 + e2 > limit or work1 + work2 > budget:
                        continue
                    gas = max(40 * size, 16 * size + execution(raw + 1))
                    signer = W - budget + work1 + work2
                    assert raw <= raw_cap and gas <= 189168 and signer <= W
                    candidate = (
                        gas,
                        signer,
                        raw,
                        (u, w1, l, l * (w1 - 1) - e1),
                        (v, w2, m, m * (w2 - 1) - e2),
                    )
                    if best is None or candidate < best:
                        best = candidate
    result = dict(row, allocations_tested=tested)
    if best is not None:
        gas, signer, raw, layer1, layer2 = best
        result["best"] = dict(gas=gas, signer=signer, raw=raw, layers=(layer1, layer2))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("screen", type=Path)
    args = parser.parse_args()
    data = json.loads(args.screen.read_text())
    data["exact_results"] = [
        solve(row, data.get("absolute_raw_envelope", V)) for row in data["gas_residual"]
    ]
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
