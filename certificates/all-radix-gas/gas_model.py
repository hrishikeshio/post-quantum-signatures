"""Gas equations for full-word WOTS+C with FORS+C or PORS+FP.

The short-coefficient hash objective is printed in the Wave 3 brief.
The operation objective uses the exact decimal constants and the independent
operation-count routine at nconsigny/EVM-SPHINCs-Parameters@00d42449.
All totals assume zero zero-bytes in calldata and exclude the transaction base.
"""
from fractions import Fraction


def raw_compute(hashes):
    return round(Fraction(36_117_580 + 194_204 * hashes, 1000))


def source_compute(ops):
    return round(Fraction(361_175_811_518_324_500 + 1_942_041_884_816_754 * ops, 10**13))


def total_gas(size, compute):
    return max(40 * size, 16 * size + compute)


def measure(family, h, d, a, k, w, length, target, m=0):
    if d < 1 or h < d or h % d or w < 2 or length < 1 or k < 1 or a < 1:
        raise ValueError("Invalid tree or word dimensions")
    deficit = length * (w - 1) - target
    if not 0 <= deficit <= length * (w - 1) or m < 0:
        raise ValueError("Invalid WOTS target or Octopus cutoff")
    common_hashes = h + d * (2 + deficit)
    common_bytes = 32 + 4 * d + 16 * (h + d * length)
    if family == "fors":
        if m:
            raise ValueError("FORS+C has no Octopus cutoff")
        leaves_and_paths = (k - 1) * (a + 1)
        size = common_bytes + 16 * leaves_and_paths
        hashes = common_hashes + leaves_and_paths + 2
        ops = common_hashes + leaves_and_paths + 3
    elif family == "pors":
        size = common_bytes + 16 * (k + m)
        hashes = common_hashes + 1 + k + m
        height = ((k << a) - 1).bit_length()
        ops = common_hashes + 2 * m + k + 5 * height + 27
    else:
        raise ValueError("Unknown signature family")
    return size, hashes, ops, total_gas(size, raw_compute(hashes)), total_gas(size, source_compute(ops))
