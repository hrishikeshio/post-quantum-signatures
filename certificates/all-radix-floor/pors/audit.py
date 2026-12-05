"""Integer bounds for strict improvements to dual-budget PORS+FP profiles."""

from collections import Counter
from functools import cache
from math import comb
import argparse

W, V, SCALE = 10_000_000, 450, 1 << 640


def ceildiv(n, d):
    return (n + d - 1) // d


@cache
def wmin(l, model):
    if model == "free":
        return 2
    power, target = (l, 2**128) if model == "full" else (l + 1, 2**128 + 1)
    lo, hi = 1, 1 << (128 // power + 1)
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if mid**power >= target:
            hi = mid
        else:
            lo = mid
    return hi


@cache
def masses(q, h):
    H = 1 << h
    q = min(q, 128 * H)
    exp = q
    base = SCALE - (SCALE >> h)
    mass = SCALE
    while exp:
        if exp % 2:
            mass = mass * base // SCALE
        base = base * base // SCALE
        exp //= 2
    out = []
    for r in range(1, min(q, 384) + 1):
        mass = mass * (q - r + 1) // ((H - 1) * r)
        if mass == 0:
            break
        out.append(mass)
    return out


@cache
def insecure(q, h, k, a):
    t = k << a
    limit = comb(t, k) * (SCALE >> 128)
    r = q // (2 << h)
    if r and comb(min(r * k, t), k) * (SCALE >> 3) > limit:
        return True
    partial = 0
    for r, mass in enumerate(masses(q, h), 1):
        partial += mass * comb(min(k * r, t), k)
        if partial > limit:
            return True
    return False


@cache
def first_height(q, k, a):
    lo, hi = 0, 192
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if insecure(q, mid, k, a):
            lo = mid
        else:
            hi = mid
    return lo + 1


@cache
def octopus(t, k):
    if not k or t == 1:
        return {0: 1}
    H = (t - 1).bit_length()
    L = 1 if H == 1 else min(1 << (H - 1), t - (1 << (H - 2)))
    R = t - L
    out = Counter()
    for i in range(max(0, k - R), min(k, L) + 1):
        for m, n in octopus(L, i).items():
            for j, c in octopus(R, k - i).items():
                out[m + j + (i in (0, k))] += n * c
    assert sum(out.values()) == comb(t, k)
    return dict(out)


@cache
def mean_attempt(t, k, m):
    favorable = sum(count for size, count in octopus(t, k).items() if size <= m)
    return ceildiv(comb(t, k), favorable) if favorable else W + 1


@cache
def word_count(l, w, D):
    if D < 0:
        return 0
    return sum(
        (-1) ** j * comb(l, j) * comb(D - j * w + l - 1, l - 1)
        for j in range(min(l, D // w) + 1)
    )


def hash_gas(l):
    return 30 + 6 * ceildiv(28 + 16 * l, 32)


def resolve(q, h, d, k, a, w, l, S):
    u = h // d
    t = k << a
    D = (w - 1) * l - S
    aw = ceildiv(w**l, word_count(l, w, D))
    tree = d * ((1 << u) * (l * w + 2) - 1 + aw)
    gas_tree = 42 * tree + (hash_gas(l) - 42) * (d << u)
    gas_fors = 42 * (k - 1) * (3 * (1 << a) - 1) + hash_gas(k - 1) + 96 * (1 << a)
    start = (k - 1) * a - 22
    assert start >= min(octopus(t, k))
    for m in range(start, start + 20):
        A = mean_attempt(t, k, m)
        if (
            100 * (42 * (3 * t - 1) + 96 * A) - 111 * gas_fors < 11 * gas_tree
            or m == start + 19
        ):
            size = 32 + 4 * d + 16 * (h + d * l + k + m)
            return size, tree + 3 * t - 1 + 2 * A, 1 + h + k + m + d * (2 + D), m


@cache
def unclipped_risk(q, h, k, a):
    """Return numerator and denominator of E[C(kR,k)] / C(k*2^a,k)."""
    H = 1 << h
    numerator = 0
    for j in range(1, min(k, q) + 1):
        # Choose the j occupied signature blocks, then a subset meeting all j.
        onto = sum((-1) ** (j - i) * comb(j, i) * comb(k * i, k) for i in range(j + 1))
        numerator += onto * comb(q, j) * H ** (k - j)
    return numerator, comb(k << a, k) * H**k


@cache
def clipping_still_insecure(q, h, k, a):
    """Prove strict failure despite clipping, or leave the shape unresolved."""
    numerator, denominator = unclipped_risk(q, h, k, a)
    gap = (numerator << 128) - denominator
    if gap <= 0:
        return False
    threshold = (1 << a) + 1
    if q < threshold:
        return True
    # Clipping only changes R >= threshold. On this event the normalized
    # loss is at most C(kq,k)/C(k*2^a,k). Markov applied to C(R,u) bounds
    # the event probability by C(q,u)/(2^(h*u) C(threshold,u)).
    u = min(32, threshold)
    loss_num = comb(k * q, k) * comb(q, u)
    loss_den = comb(k << a, k) * comb(threshold, u) * (1 << (h * u))
    return gap * loss_den > denominator * (loss_num << 128)


def audit(logq, model, record, verbose=False, *, layers=None):
    if layers is not None and layers < 1:
        raise ValueError("layers must be positive")
    q = 1 << logq
    stats = Counter()
    unresolved = []
    for k in range(1, record // 16 + 1):
        for a in range(1, 23):
            start = (k - 1) * a - 22
            least = max(0, start)
            t = k << a
            if 3 * t > W or 32 + 16 * (k + least) >= record:
                break
            h0 = first_height(q, k, a)
            for d in range(1, (record - 32 - 16 * (h0 + k + least)) // 20 + 1):
                if layers is not None and d != layers:
                    continue
                for u in range(ceildiv(h0, d), 23):
                    h = d * u
                    for l in range(
                        1, (record - 33 - 4 * d - 16 * (h + k + least)) // (16 * d) + 1
                    ):
                        mcap = (record - 33 - 4 * d) // 16 - h - d * l - k
                        low = wmin(l, model)
                        if model == "floor" and low**l > 2**128:
                            continue
                        n = d << u
                        tree = n * (l * low + 2) - d
                        if tree + d * low + 3 * t + 1 > W:
                            continue
                        D = (V - 1 - h - k - least) // d - 2
                        if D < 0:
                            continue
                        Amax = (W - tree - (3 * t - 1) - 2) // d
                        if low**l > Amax * comb(D + l - 1, l - 1):
                            continue
                        if d == 1 and clipping_still_insecure(q, h, k, a):
                            stats["clipped_risk_exclusion"] += 1
                            continue
                        stats["pre_octopus"] += 1
                        shape = (h, d, k, a, l, low, mcap)
                        A = mean_attempt(t, k, mcap)
                        Hmax = W - (3 * t - 1) - 2 * A
                        if Hmax < tree + d * low:
                            stats["signer_exclusion"] += 1
                            if verbose:
                                print(
                                    "signer",
                                    shape,
                                    tree + d * low + (3 * t - 1) + 2 * A,
                                )
                            continue
                        if start < min(octopus(t, k)):
                            stats["undefined_start"] += 1
                            if verbose:
                                print("undefined start", shape)
                            continue
                        gas_fors = (
                            42 * (k - 1) * (3 * (1 << a) - 1)
                            + hash_gas(k - 1)
                            + 96 * (1 << a)
                        )
                        residual = (
                            100 * (42 * (3 * t - 1) + 96 * A)
                            - 111 * gas_fors
                            - 11 * (42 * Hmax + (hash_gas(l) - 42) * n)
                        )
                        if mcap < start + 19 and residual >= 0:
                            stats["chooser_exclusion"] += 1
                            if verbose:
                                print("chooser", shape, residual)
                            continue
                        # All smaller thresholds are at least as costly. Any
                        # threshold admitting a signer must have this many nodes.
                        mlo = least
                        while (
                            mlo < mcap
                            and 2 * mean_attempt(t, k, mlo)
                            > W - tree - d * low - 3 * t + 1
                        ):
                            mlo += 1
                        D = (V - 1 - h - k - mlo) // d - 2
                        if D < 0:
                            stats["negative_verifier_budget"] += 1
                            continue
                        # Uncapped nonnegative deficit compositions bound the
                        # number of target-sum words for every w.
                        maxways = comb(D + l - 1, l - 1)
                        num_radices = 0
                        for w in range(low, ((Hmax + d - d * low) // n - 2) // l + 1):
                            if model == "floor" and w**l > 2**128:
                                break
                            if w**l * d > (Hmax - (n * (l * w + 2) - d)) * maxways:
                                break
                            stats["explicit_radices"] += 1
                            num_radices += 1
                            for deficit in range(min(D, (w - 1) * l) + 1):
                                count = word_count(l, w, deficit)
                                if not count:
                                    continue
                                aw = ceildiv(w**l, count)
                                if n * (l * w + 2) - d + d * aw > Hmax:
                                    continue
                                S = (w - 1) * l - deficit
                                size, sign, verify, m = resolve(q, h, d, k, a, w, l, S)
                                if size < record and sign <= W and verify <= V:
                                    unresolved.append(
                                        (h, d, k, a, w, l, S, m, size, sign, verify)
                                    )
                        stats[
                            "direct_shapes" if num_radices else "radix_exclusion"
                        ] += 1
                        if verbose:
                            print("radices", shape, num_radices)
    print(
        logq,
        model,
        record,
        dict(stats),
        "unexcluded",
        len(unresolved),
        unresolved[:8],
        flush=True,
    )
    return unresolved


RECORDS = {
    (16, "full"): (2792, (24, 2, 9, 13, 24, 28, 480), 9698479, 449, 83),
    (20, "full"): (3000, (24, 2, 8, 16, 22, 29, 450), 9903881, 450, 95),
    (16, "floor"): (2760, (24, 2, 9, 13, 24, 27, 466), 9675993, 431, 83),
    (20, "floor"): (2936, (24, 2, 8, 16, 24, 27, 463), 9981219, 448, 95),
    (16, "free"): (1848, (36, 2, 9, 11, 10, 1, 9), 6918305, 116, 66),
    (20, "free"): (1912, (40, 2, 9, 11, 2, 1, 1), 9015441, 120, 66),
}


SINGLE_TREE = {
    16: (2980, (14, 1, 9, 17, 8, 43, 206), 9997696, 239, 118),
    20: (3764, (14, 1, 13, 16, 12, 36, 281), 9967629, 315, 170),
}


def verify_witness(logq, model, record=None):
    size, params, sign, verify, m = RECORDS[logq, model] if record is None else record
    h, d, k, a, w, l, S = params
    if model == "floor":
        assert w**l <= 2**128 < w ** (l + 1)
    if model == "full":
        assert w ** (l - 1) < 2**128 <= w**l
    q = 1 << logq
    numerator, denominator = unclipped_risk(q, h, k, a)
    assert (numerator << 128) <= denominator
    assert resolve(q, h, d, k, a, w, l, S) == (size, sign, verify, m)
    assert sign <= W and verify <= V
    print("witness", logq, model, params, (size, sign, verify, m))


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("logq", type=int, nargs="?")
    args.add_argument("model", choices=("floor", "full", "free"), nargs="?")
    args.add_argument("record", type=int, nargs="?")
    args.add_argument("--verbose", action="store_true")
    opts = args.parse_args()
    if opts.logq is None:
        for (logq, model), (record, *_) in RECORDS.items():
            verify_witness(logq, model)
            assert not audit(logq, model, record, opts.verbose)
    else:
        verify_witness(opts.logq, opts.model)
        assert not audit(
            opts.logq,
            opts.model,
            opts.record or RECORDS[opts.logq, opts.model][0],
            opts.verbose,
        )
