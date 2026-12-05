"""Exclude strict size improvements in the capacity-128 FORS+C envelope."""

from collections import Counter
from functools import cache
from math import comb
from time import monotonic
from typing import NamedTuple

CAP = 10_000_000
UNIT = 1 << 512
CAPACITY = 1 << 128


class Witness(NamedTuple):
    size: int
    h: int
    d: int
    k: int
    a: int
    z: int
    w: int
    l: int
    target: int
    signing: int
    verification: int


def ceildiv(n, d):
    return (n + d - 1) // d


@cache
def minimum_radix(l, floor_chains):
    lo, hi = 1, 1 << ceildiv(128, l)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid ** (l + 1) > CAPACITY if floor_chains else mid**l >= CAPACITY:
            hi = mid
        else:
            lo = mid
    return hi


def down_power(x, n):
    y = UNIT
    while n:
        if n % 2:
            y = y * x // UNIT
        x = x * x // UNIT
        n //= 2
    return y


def up_power(x, n):
    y = UNIT
    while n:
        if n % 2:
            y = ceildiv(y * x, UNIT)
        x = ceildiv(x * x, UNIT)
        n //= 2
    return y


@cache
def precise_required_z(q, h, k, a):
    """Expand E[(1-(1-1/A)^R)^(k-1)] exactly, interval-evaluate powers."""
    H, A = 1 << h, 1 << a
    low = high = 0
    for j in range(k):
        denom = H * (A**j)
        numer = denom - A**j + (A - 1) ** j
        lo = down_power(UNIT * numer // denom, q)
        hi = up_power(ceildiv(UNIT * numer, denom), q)
        if j % 2:
            low -= comb(k - 1, j) * hi
            high -= comb(k - 1, j) * lo
        else:
            low += comb(k - 1, j) * lo
            high += comb(k - 1, j) * hi
    # The dyadic interval must decide which side of every relevant 128-bit
    # security threshold this shape lies on. Refuse ambiguity.
    high_z = max(a, (ceildiv(high * CAPACITY, UNIT) - 1).bit_length())
    assert high * CAPACITY <= UNIT << high_z
    assert high_z == a or low * CAPACITY > UNIT << (high_z - 1)
    return high_z


@cache
def binomial_masses(q, h):
    H = 1 << h
    assert H <= UNIT
    q = min(q, 64 * H)
    mass = down_power(UNIT - UNIT // H, q)
    result = []
    for r in range(1, min(q, 384) + 1):
        mass = mass * (q - r + 1) // (r * (H - 1))
        if mass == 0:
            break
        result.append(mass)
    return result


@cache
def unground_security_lower(q, h, k, a):
    """Downward-rounded first 384 positive summands, before the 2^-z factor."""
    hit = total = 0
    for mass in binomial_masses(q, h):
        hit += (UNIT - hit) >> a
        total += mass * down_power(hit, k - 1) // UNIT
    return total


def choose_count(w, l, e):
    """Coefficient of x^e in (1+x+...+x^(w-1))^l by inclusion-exclusion."""
    return sum(
        (-1) ** j * comb(l, j) * comb(e - j * w + l - 1, l - 1)
        for j in range(min(l, e // w) + 1)
    )


def audit(q, threshold, floor_chains=False, extra_grind=True, *, layers=None):
    if layers is not None and layers < 1:
        raise ValueError("layers must be positive")
    stats = Counter()
    results = []
    # Discard lengths already impossible at a 450-step per-layer deficit,
    # even before charging other costs. This also bounds min(w^l) on
    # the mathematical floor-log convention without assuming 128-bit capacity.
    lengths = []
    for l in range(1, threshold // 16 + 1):
        w = minimum_radix(l, floor_chains)
        if floor_chains and w**l > CAPACITY:
            continue
        if w**l <= CAP * comb(450 + l - 1, l - 1):
            lengths.append((l, w))
    least_words = min(w**l for l, w in lengths)
    least_lw = min(l * w for l, w in lengths)
    for d in range(1, (threshold - 1 - 32) // 36 + 1):
        if layers is not None and d != layers:
            continue
        for u in range(1, 23):
            h = d * u
            room = (threshold - 1 - 32 - 4 * d) // 16 - h
            if room <= d:
                continue
            for k in range(2, (room - d) // 2 + 2):
                for a in range(1, 23):
                    f = (k - 1) * (a + 1)
                    max_l = (room - f) // d
                    if max_l < 1:
                        break
                    base_fors = (k - 1) * (3 * (1 << a) - 1) + 1
                    min_tree = d * ((1 << u) * (least_lw + 2) - 1)
                    free = CAP - base_fors - min_tree - d
                    if free < 2 * (1 << a):
                        break
                    max_z = (free // 2).bit_length() - 1
                    # Residual WOTS chain deficit per layer allowed by the verifier.
                    v = (450 - 2 - h - f) // d - 2
                    if v < 0:
                        break
                    # z >= a forces at least two hash calls on each of 2^a
                    # attempts. Give every remaining hash to WOTS grinding.
                    max_attempts = (CAP - base_fors - min_tree - 2 * (1 << a)) // d
                    if max_attempts * comb(v + max_l - 1, max_l - 1) < least_words:
                        continue
                    lower = unground_security_lower(q, h, k, a)
                    zmin = max(a, ceildiv(lower * CAPACITY, UNIT).bit_length() - 1)
                    if (UNIT << zmin) < lower * CAPACITY:
                        zmin += 1
                    if zmin > max_z or (not extra_grind and zmin > a):
                        continue
                    zmin = precise_required_z(q, h, k, a)
                    if zmin > max_z or (not extra_grind and zmin > a):
                        continue
                    stats["relaxed shapes"] += 1
                    for l, w in lengths:
                        if l > max_l:
                            break
                        n = 1 << u
                        crude = comb(v + l - 1, l - 1)
                        while True:
                            tree = d * (n * (l * w + 2) - 1)
                            left = CAP - tree - base_fors - 2 * (1 << zmin)
                            if left < d:
                                break
                            max_wots = left // d
                            if floor_chains and w**l > CAPACITY:
                                break
                            if w**l > crude * max_wots:
                                break
                            # Every S maps bijectively to e=l(w-1)-S.
                            for e in range(min(v, l * (w - 1)) + 1):
                                count = choose_count(w, l, e)
                                attempts = ceildiv(w**l, count)
                                if attempts <= max_wots:
                                    stats["feasible radix/length pairs"] += 1
                                    value = Witness(
                                        32 + 16 * (f + h + d * l) + 4 * d,
                                        h,
                                        d,
                                        k,
                                        a,
                                        zmin,
                                        w,
                                        l,
                                        l * (w - 1) - e,
                                        tree
                                        + base_fors
                                        + 2 * (1 << zmin)
                                        + d * attempts,
                                        2 + h + f + d * (e + 2),
                                    )
                                    results.append(value)
                                    break
                            w += 1
    return stats, sorted(results)


if __name__ == "__main__":
    for logq, threshold, floor in (
        (16, 3145, False),
        (20, 3273, False),
        (16, 3145, True),
        (20, 3273, True),
    ):
        start = monotonic()
        stats, survivors = audit(1 << logq, threshold, floor_chains=floor)
        print(
            logq,
            threshold,
            "floor",
            floor,
            stats,
            "total candidates",
            len(survivors),
            "seconds",
            round(monotonic() - start, 2),
            flush=True,
        )
        for convention in ("floor",) if floor else ("full-word", "ceiling"):
            for z_mode in ("z>=a", "z=a"):
                valid = [
                    r
                    for r in survivors
                    if (z_mode == "z>=a" or r.a == r.z)
                    and (convention != "ceiling" or r.w ** (r.l - 1) < CAPACITY)
                ]
                print(
                    convention,
                    z_mode,
                    "all d",
                    valid[:1],
                    "d>=2",
                    next((r for r in valid if r.d >= 2), None),
                    flush=True,
                )
