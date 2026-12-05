"""Gas-capped PORS+FP with independent layer parameters and at least two layers."""

import argparse
from bisect import bisect_left, bisect_right
from functools import cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CERTS = HERE.parent
sys.path.insert(0, str(CERTS / "split-pors"))
import search as geom  # noqa: E402
from exact import layers, threshold, rounded_execution  # noqa: E402
from audit import hash_gas, mean_attempt, unclipped_risk, wmin  # noqa: E402

GAS = 189168
TILTS = (0, 5000, 20000, 80000, 300000)


@cache
def max_ops(size):
    lo, hi = 0, 1000
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if max(40 * size, 16 * size + rounded_execution(mid)) <= GAS:
            lo = mid
        else:
            hi = mid
    return lo


def basework(u, length):
    w = wmin(length, "full")
    return (1 << u) * (length * w + 2) - 1 + w


class BestDeficit:
    """Range minima over layer options sorted by signer work."""

    def __init__(self, options):
        self.cost = [c for c, e, w in options]
        n = self.n = len(options)
        tree = self.tree = [(geom.V + 1, 0, 0)] * n + [(e, c, w) for c, e, w in options]
        for i in reversed(range(1, n)):
            tree[i] = min(tree[2 * i], tree[2 * i + 1])

    def find(self, low, high):
        left = bisect_left(self.cost, low) + self.n
        right = bisect_right(self.cost, high) + self.n
        best = (geom.V + 1, 0, 0)
        while left < right:
            if left % 2:
                best = min(best, self.tree[left])
                left += 1
            if right % 2:
                right -= 1
                best = min(best, self.tree[right])
            left //= 2
            right //= 2
        return best


class DirectDeficit:
    """Independent pair join, traversing every right entry in the permitted cost window."""

    def __init__(self, options):
        self.cost = [c for c, e, w in options]
        self.options = options

    def find(self, low, high):
        left = bisect_left(self.cost, low)
        right = bisect_right(self.cost, high)
        return min(
            ((e, c, w) for c, e, w in self.options[left:right]),
            default=(geom.V + 1, 0, 0),
        )


def best_pair(h, k, a, m, digits, raw, budget, size, join):
    base = (k - 1) * a - 22
    lower = threshold(k, a, m) if m < base + 19 else -1
    upper = (
        threshold(k, a, m - 1) if m > base else 11 * hash_gas(geom.MAX_LENGTH) * geom.W
    )
    best = None
    for u in range(max(1, h - geom.MAX_HEIGHT), min(h // 2, geom.MAX_HEIGHT) + 1):
        v = h - u
        for length in range(geom.FIRST_LENGTH, digits - geom.FIRST_LENGTH + 1):
            other_length = digits - length
            if u == v and other_length < length:
                continue
            a1, a2 = basework(u, length), basework(v, other_length)
            shift = (hash_gas(length) - 42) * (1 << u) + (
                hash_gas(other_length) - 42
            ) * (1 << v)
            low = max(0, (lower - 11 * shift) // 462 + 1)
            high = min(budget, (upper - 11 * shift) // 462)
            if (
                low > high
                or a1 + a2 > high
                or geom.E_MIN[length] + geom.E_MIN[other_length] > raw
            ):
                continue
            left = layers(u, length, raw - geom.E_MIN[other_length], high - a2)
            right = layers(v, other_length, raw - geom.E_MIN[length], high - a1)
            if not left or not right:
                continue
            choose = join(right)
            for c1, e1, w1 in left:
                e2, c2, w2 = choose.find(low - c1, high - c1)
                if e1 + e2 > raw:
                    continue
                verifier = 1 + h + k + m + 4 + e1 + e2
                ops = verifier + m + 5 * ((k << a) - 1).bit_length() + 26
                gas = max(40 * size, 16 * size + rounded_execution(ops))
                candidate = (
                    gas,
                    c1 + c2 + geom.W - budget,
                    verifier,
                    (u, w1, length, e1),
                    (v, w2, other_length, e2),
                    h,
                    k,
                    a,
                    m,
                    ops,
                )
                if best is None or candidate < best:
                    best = candidate
    return best


def search(logq, ceiling, gas_only=False, direct=False):
    limit = (ceiling - 32) // 16
    geom.V = max_ops(0) if gas_only else 450
    geom.MAX_LENGTH = limit
    geom.E_MIN = {length: geom.min_excess(length) for length in range(1, limit + 1)}
    geom.FIRST_LENGTH = min(length for length, e in geom.E_MIN.items() if e <= geom.V)
    geom.MAX_HEIGHT = (
        geom.W // min(length * wmin(length, "full") + 2 for length in geom.E_MIN)
    ).bit_length() - 1
    geom.relax.cache_clear()
    # The previously published mixed-layer byte floor applies also with the extra gas cap.
    known = 0 if gas_only else (2792 if logq == 16 else 2984)
    cells = []
    for k in range(1, limit + 1):
        for a in range(1, 23):
            t = k << a
            start = (k - 1) * a - 22
            if 3 * t + 1 > geom.W or 32 + 16 * (k + max(start, 0)) > ceiling:
                break
            minimum = geom.first_height(1 << logq, k, a)
            assert minimum == 1 or geom.insecure(1 << logq, minimum - 1, k, a)
            for d in range(
                2,
                (ceiling - 32 - 16 * (minimum + k + max(0, start)))
                // (4 + 16 * geom.FIRST_LENGTH)
                + 1,
            ):
                for h in range(max(minimum, d), d * geom.MAX_HEIGHT + 1):
                    lmax = (ceiling - 32 - 4 * d) // 16 - h - k - max(0, start)
                    if (
                        lmax < d * geom.FIRST_LENGTH
                        or geom.relax(d, h, lmax, 0) > geom.W - 3 * t - 1
                    ):
                        continue
                    if start < min(geom.octopus(t, k)):
                        continue
                    for m in range(start, start + 20):
                        signer = geom.W - (3 * t - 1 + 2 * mean_attempt(t, k, m))
                        head = 32 + 4 * d + 16 * (h + k + m)
                        for digits in range(
                            max(d * geom.FIRST_LENGTH, (known - head + 15) // 16),
                            (ceiling - head) // 16 + 1,
                        ):
                            size = head + 16 * digits
                            raw = (
                                min(
                                    geom.V,
                                    max_ops(size) - m - 5 * (t - 1).bit_length() - 26,
                                )
                                - 1
                                - h
                                - k
                                - m
                                - 2 * d
                            )
                            if raw < 0 or any(
                                geom.relax(d, h, digits, b) > signer + b * raw
                                for b in TILTS
                            ):
                                continue
                            cells.append((size, d, h, k, a, m, digits, raw, signer))
    cells.sort()
    unresolved = []
    best = None
    for size, d, h, k, a, m, digits, raw, budget in cells:
        if best and size > best[0]:
            break
        if d != 2:
            unresolved.append((size, d, h, k, a, m, digits))
            continue
        row = best_pair(
            h,
            k,
            a,
            m,
            digits,
            raw,
            budget,
            size,
            DirectDeficit if direct else BestDeficit,
        )
        if row:
            risk_n, risk_d = unclipped_risk(1 << logq, h, k, a)
            if risk_n << 128 > risk_d:
                unresolved.append((size, d, h, k, a, m, digits))
                continue
            if best is None or (size, row) < best:
                best = (size, row)
    result = None
    if best:
        size, (gas, signer, raw, left, right, h, k, a, m, ops) = best
        result = dict(
            bytes=size,
            raw=raw,
            gas=gas,
            signer=signer,
            queries=1 << logq,
            ops=ops,
            h=h,
            k=k,
            a=a,
            m=m,
            layers_by_deficit=[left, right],
        )
    return dict(
        logq=logq,
        ceiling=ceiling,
        gas_only=gas_only,
        cells=len(cells),
        best=result,
        unresolved=unresolved,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logq", type=int, choices=(16, 20))
    parser.add_argument("ceiling", type=int)
    parser.add_argument("--gas-only", action="store_true")
    parser.add_argument("--direct", action="store_true")
    args = parser.parse_args()
    if not 2792 <= args.ceiling <= 3544:
        parser.error("Supported replay ceilings range from 2792 to 3544 bytes")
    print(
        json.dumps(
            search(args.logq, args.ceiling, args.gas_only, args.direct), indent=2
        )
    )
