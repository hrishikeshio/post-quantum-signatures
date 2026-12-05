"""Gas-only nonuniform FORS+C exclusion grid using a gas-implied raw envelope."""

import argparse
from collections import Counter
from functools import cache
import json
from math import comb
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
SPLIT = runpy.run_path(str(HERE.parent / "split-fors/search.py"))
minimum_radix, passes = SPLIT["PORS"]["wmin"], SPLIT["passes"]
max_hashes = SPLIT["STOCK"]["max_hashes"]
W, GAS = 10_000_000, 189168
# Calldata and the execution regression are nondecreasing in bytes.
# Every signature has at least 32 bytes, and ops = raw + 1.
V = max_hashes(GAS, 32) - 1


def search(power, mode, ceiling):
    counts = Counter()
    p = 1 << power
    upper_length = (ceiling - 32) // 16
    w = {l: minimum_radix(l, "full") for l in range(1, upper_length + 1)}
    e = {
        l: next(
            (e for e in range(V + 1) if W * comb(e + l - 1, l - 1) >= w[l] ** l), V + 1
        )
        for l in w
    }
    ell = min(l for l in e if e[l] <= V)
    leaf = min(l * w[l] + 2 for l in w)
    max_u = (W // leaf).bit_length() - 1

    @cache
    def relax(d, h, total, tilt):
        if d == 0:
            return 0 if h == total == 0 else 2 * W + 1
        if not d <= h <= d * max_u or total < d * ell:
            return 2 * W + 1
        if d == 1:
            return (1 << h) * (total * w[total] + 2) - 1 + w[total] + tilt * e[total]
        return min(
            (1 << u) * (l * w[l] + 2)
            - 1
            + w[l]
            + tilt * e[l]
            + relax(d - 1, h - u, total - l, tilt)
            for u in range(max(1, h - (d - 1) * max_u), min(max_u, h - d + 1) + 1)
            for l in range(ell, total - (d - 1) * ell + 1)
        )

    residual = []
    for d in range(1, (ceiling - 32) // (4 + 16 * (ell + 1)) + 1):
        for h in range(d, d * max_u + 1):
            room = (ceiling - 32 - 4 * d) // 16 - h
            if room < d * ell:
                continue
            for k in range(1, (room - d * ell) // 2 + 2):
                for a in range(1, 23):
                    nodes = (k - 1) * (a + 1)
                    lmax = room - nodes
                    forest = (k - 1) * (3 * (1 << a) - 1) + 1
                    budget = W - forest - (2 << a)
                    if lmax < d * ell or budget < 0:
                        break
                    if relax(d, h, lmax, 0) > budget:
                        # At tilt zero a shorter length can still be cheaper.
                        if all(
                            relax(d, h, total, 0) > budget
                            for total in range(d * ell, lmax)
                        ):
                            break
                    counts["signer_geometry"] += 1
                    if mode in ("stock", "fixed"):
                        z = a
                        if not passes(p, h, k, a, None if mode == "stock" else z):
                            continue
                    else:
                        start, end = a, ((W - forest) // 2).bit_length() - 1
                        if not passes(p, h, k, a, end):
                            continue
                        while start < end:
                            mid = (start + end) // 2
                            if passes(p, h, k, a, mid):
                                end = mid
                            else:
                                start = mid + 1
                        z = start
                        budget = W - forest - (2 << z)
                    counts["secure_geometry"] += 1
                    base = 2 + h + nodes + 2 * d
                    for total in range(d * ell, lmax + 1):
                        size = 32 + 4 * d + 16 * (h + nodes + total)
                        raw = max_hashes(GAS, size) - 1 - base
                        if raw < 0 or any(
                            relax(d, h, total, t) > budget + t * raw
                            for t in (0, 5000, 20000, 80000, 300000)
                        ):
                            counts["grid_excluded"] += 1
                        else:
                            residual.append(
                                dict(
                                    h=h,
                                    d=d,
                                    k=k,
                                    a=a,
                                    z=z,
                                    total_length=total,
                                    byte_size=size,
                                    gas_raw_deficit_limit=raw,
                                    budget=budget,
                                )
                            )
    return dict(
        power=power,
        mode=mode,
        ceiling=ceiling,
        absolute_raw_envelope=V,
        minimum_layer_length=ell,
        counts=counts,
        gas_residual=residual,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("power", type=int, choices=(16, 20))
    parser.add_argument("mode", choices=("stock", "fixed", "effective"))
    parser.add_argument("--ceiling", type=int)
    args = parser.parse_args()
    print(
        json.dumps(
            search(
                args.power, args.mode, args.ceiling or {16: 2980, 20: 3192}[args.power]
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
