"""Exact FORS+C arithmetic for the full-word cost and risk models."""

from functools import cache
from math import comb

CAP = 10_000_000
UNIT = 1 << 512
CAPACITY = 1 << 128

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


SCALE = 10**14
INTERCEPT = 3_611_758_115_183_245_000
SLOPE = 19_420_418_848_167_540
SHORT_INTERCEPT = 3_611_758 * 10**12
SHORT_SLOPE = 194_204 * 10**11
assert INTERCEPT * 10**11 == 3_611_758_115_183_245 * SCALE
assert SLOPE * 10**13 == 1_942_041_884_816_754 * SCALE


def calibrated(ops, short=False):
    """Round to nearest, ties to even, as in costs.sage."""
    intercept, slope = (SHORT_INTERCEPT, SHORT_SLOPE) if short else (INTERCEPT,SLOPE)
    floor, remainder = divmod(intercept + slope*ops, SCALE)
    return floor + (2*remainder > SCALE or (2*remainder == SCALE and floor%2 == 1))


def gas(size, ops, short=False):
    return max(40*size, 16*size + calibrated(ops,short))


@cache
def max_hashes(limit, size, short=False):
    """Maximum H allowed by the smaller, simplified gas objective."""
    if gas(size, 0, short) > limit:
        return -1
    # A nearest rounding is always at least the unrounded value minus 1/2.
    intercept, slope = (SHORT_INTERCEPT, SHORT_SLOPE) if short else (INTERCEPT,SLOPE)
    relaxed = ((limit - 16*size)*SCALE + SCALE//2 - intercept)//slope
    return relaxed if gas(size, relaxed,short) <= limit else relaxed-1
