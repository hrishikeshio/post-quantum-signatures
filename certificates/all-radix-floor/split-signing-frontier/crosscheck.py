"""Cross-check each surviving geometry using exact byte equality and bounded digit counts."""

from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from math import comb
from pathlib import Path
import argparse
import json
import sys


@cache
def minimum_radix(length):
    lo, hi = 1, 1 << ((128 + length - 1) // length)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**length >= 1 << 128:
            hi = mid
        else:
            lo = mid
    return hi


@lru_cache(maxsize=512)
def coefficients(length, radix, last):
    # Sliding sums of the preceding polynomial, truncated at the raw-hash cap.
    values = [1] + [0] * last
    for _ in range(length):
        next_values = []
        total = 0
        for e, value in enumerate(values):
            total += value
            if e >= radix:
                total -= values[e - radix]
            next_values.append(total)
        values = next_values
    return values


def min_work(height, length):
    return (1 << height) * (length * minimum_radix(length) + 2)


@lru_cache(maxsize=256)
def choices(height, length, max_excess, cap):
    results = []
    count_trees = 1 << height
    for radix in range(minimum_radix(length), ((cap // count_trees) - 2) // length + 2):
        tree = count_trees * (length * radix + 2) - 1
        room = cap - tree
        # Removing the upper bound on each digit bounds every coefficient.
        if (
            room <= 0
            or room * comb(max_excess + length - 1, length - 1) < radix**length
        ):
            break
        domain = radix**length
        last = min(max_excess, (radix - 1) * length)
        counts = coefficients(length, radix, last)
        for excess, count in enumerate(counts):
            if count and count * room >= domain:
                results.append((tree + (domain + count - 1) // count, excess, radix))
    return sorted(results)


def run(screen, wanted):
    from replay import kgas, proof_counts

    passing = []
    for height, depth, k, a, cutoff, length_sum, excess_cap, budget in screen["rows"]:
        assert depth == 2 and screen["ceiling"] == 40 + 16 * (
            height + k + cutoff + length_sum
        )
        assert excess_cap == 450 - (5 + height + k + cutoff)
        t = k << a
        counts = proof_counts(t, k)
        total = comb(t, k)
        few = 3 * t - 1
        reference = 42 * (k - 1) * (3 * (1 << a) - 1) + kgas(k - 1) + 96 * (1 << a)
        start = (k - 1) * a - 22
        tests = {}
        for m in range(start, cutoff + 1):
            favorable = sum(value for size, value in counts.items() if size <= m)
            if favorable:
                attempts = (total + favorable - 1) // favorable
                tests[m] = 100 * (42 * few + 96 * attempts) - 111 * reference
        favorable = sum(value for size, value in counts.items() if size <= cutoff)
        attempts = (total + favorable - 1) // favorable
        assert budget == 10_000_000 - few - 2 * attempts
        # Every earlier qualifying comparison must fail. The final cutoff can
        # be chosen by fallback even if its own comparison fails.
        previous = [value for m, value in tests.items() if m < cutoff]
        for u in range(1, height // 2 + 1):
            v = height - u
            for l in range(1, length_sum):
                j = length_sum - l
                if u == v and l > j:
                    continue
                if min_work(u, l) + min_work(v, j) > budget:
                    continue
                shift = (kgas(l) - 42) * (1 << u) + (kgas(j) - 42) * (1 << v)
                upper = min(
                    [budget] + [(value - 11 * shift) // 462 for value in previous]
                )
                lower = (
                    0
                    if cutoff == start + 19
                    else (tests[cutoff] - 11 * shift) // 462 + 1
                )
                if upper < lower or min_work(u, l) + min_work(v, j) > upper:
                    continue
                left = choices(u, l, excess_cap, upper - min_work(v, j))
                right = choices(v, j, excess_cap, upper - min_work(u, l))
                right_costs = [cost for cost, _, _ in right]
                for work1, e1, w1 in left:
                    first = bisect_left(right_costs, lower - work1)
                    last = bisect_right(right_costs, upper - work1)
                    for index in range(first, last):
                        work2, e2, w2 = right[index]
                        if e1 + e2 <= excess_cap:
                            raw = 5 + height + k + cutoff + e1 + e2
                            ops = raw + cutoff + 5 * (t - 1).bit_length() + 26
                            # Decimal ties select the even integer.
                            price = round(
                                Fraction(
                                    361175811518324500 + 1942041884816754 * ops, 10**13
                                )
                            )
                            gas = max(
                                40 * screen["ceiling"], 16 * screen["ceiling"] + price
                            )
                            passing.append(
                                (gas, work1 + work2 + few + 2 * attempts, raw, cutoff)
                            )
    assert len(passing) == wanted["passing_enumerator_rows"]
    assert dict(Counter(row[3] for row in passing)) == {
        int(k): v for k, v in wanted["passing_cutoffs"].items()
    }
    costs = sorted(set((gas, signer, raw) for gas, signer, raw, _ in passing))
    frontier = []
    for gas, signer, raw in costs:
        if not frontier or signer < frontier[-1][1]:
            frontier.append((gas, signer, raw))
    assert frontier == [
        (v["source_gas"], v["signer"], v["raw"]) for v in wanted["frontier"]
    ]
    assert min(v[2] for v in passing) == wanted["minimum_raw_hashes"]
    return len(passing), len(frontier)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.source.resolve()))
    for power, screen in ((16, "screen16.json"), (20, "full-screen20.json")):
        given = json.loads((args.results / f"q{power}.json").read_bytes())
        counts = run(json.loads((args.source / screen).read_bytes()), given)
        print(
            f"2^{power}: independently matched {counts[0]} enumerator rows and {counts[1]} frontier costs",
            flush=True,
        )
        choices.cache_clear()
        coefficients.cache_clear()


if __name__ == "__main__":
    main()
