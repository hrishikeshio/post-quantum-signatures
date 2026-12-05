"""Exact integer byte search for the vanilla FORS predicate with fixed FORS+C costs."""

import argparse
from collections import Counter
from dataclasses import dataclass
from functools import cache
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
NEXT = HERE.parent
LOCAL_STUDY = NEXT.parent / "flagship"
SUPPORT = HERE.parents[1] / "all-radix-gas" / "fors"
if not (SUPPORT / "gas.py").is_file():
    SUPPORT = NEXT / "fors"
sys.path.insert(0, str(SUPPORT))

from audit_fors import CAP, CAPACITY, UNIT, binomial_masses, ceildiv, choose_count, down_power, minimum_radix
from gas import gas, max_hashes


GAS_CEILING = 189_168
RAW_CEILING = 450
# Derived from d*l ≤ CAP/4 and 2+h+nodes+2*d ≤ RAW_CEILING.
RAW_UNIVERSAL_BYTES = 32 + 16 * (RAW_CEILING - 2) + 4 * CAP
SOURCE_PINS = {
    "security.sage": "1f547a3060c63a0fdcbde4aa4a136a20f8d911c563ab0d852cec202850e38852",
    "costs.sage": "07c94043028d46c9f08f014fed51f01b9cc6c44c7ce547d75e5b64b5dab40f27",
}


def verify_sources(study_dir):
    for name, digest in SOURCE_PINS.items():
        data = (study_dir / name).read_bytes().replace(b"\r\n", b"\n")
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Pinned source mismatch: {study_dir / name}")


@dataclass(frozen=True)
class Limits:
    raw: int | None
    gas: int | None

    @cache
    def allowed_raw(self, size):
        if self.gas is None:
            return self.raw
        allowed = max_hashes(self.gas, size) - 1
        return allowed if self.raw is None else min(allowed, self.raw)


MODES = {
    "raw": Limits(RAW_CEILING, None),
    "both": Limits(RAW_CEILING, GAS_CEILING),
    "gas": Limits(None, GAS_CEILING),
}


def pow_directed(x, exponent, scale, *, upward):
    product = scale
    div = ceildiv if upward else int.__floordiv__
    while exponent:
        if exponent & 1:
            product = div(product * x, scale)
        x = div(x * x, scale)
        exponent >>= 1
    return product


def full_risk_interval(q, h, k, a, bits):
    """Enclose E[(1-(1-1/2^a)^R)^k] exactly, with R binomial(q, 2^-h)."""
    scale = 1 << bits
    leaves, slots = 1 << h, 1 << a
    lower = upper = 0
    A = B = 1
    for j in range(k + 1):
        den = leaves * A
        num = den - A + B
        down = pow_directed(scale * num // den, q, scale, upward=False)
        up = pow_directed(ceildiv(scale * num, den), q, scale, upward=True)
        choose = comb(k, j)
        if j & 1:
            lower -= choose * up
            upper -= choose * down
        else:
            lower += choose * down
            upper += choose * up
        A *= slots
        B *= slots - 1
    return max(0, lower), min(scale, upper), bits


@cache
def classify_stock(q, h, k, a):
    """Return secure/insecure with an integer certificate and threshold margin."""
    # The existing downward-rounded masses are at q' = min(q, 64*2^h).
    # A binomial coupling and monotonicity in R make this a lower bound at q.
    lower = hit = 0
    # This margin also records how far a rejected shape is from the decision
    # boundary. It is not needed to justify rejection by the exact inequality.
    padded_threshold = (UNIT // CAPACITY) + (UNIT // CAPACITY >> 40)
    for mass in binomial_masses(q, h):
        hit += (UNIT - hit) >> a
        lower += mass * down_power(hit, k) // UNIT
        if lower > padded_threshold:
            return "prefix-reject", (lower, None, UNIT.bit_length() - 1)
    for precision in (512, 768, 1024, 1536):
        lo, up, bits = full_risk_interval(q, h, k, a, precision)
        threshold = 1 << (bits - 128)
        if up <= threshold:
            return "interval-accept", (lo, up, bits)
        if lo > threshold:
            return "interval-reject", (lo, up, bits)
    raise ArithmeticError(f"Unclassified vanilla risk: q={q}, h={h}, k={k}, a={a}")


@cache
def compositions(e, length):
    return comb(e + length - 1, length - 1)


def search(power, limits, *, single, ceiling):
    """Exhaust every size through the inclusive ceiling for one regime."""
    q = 1 << power
    counts = Counter()
    best = None
    lengths = tuple(
        (l, minimum_radix(l, False)) for l in range(1, ceiling // 16 + 1)
        if CAP * compositions(limits.allowed_raw(0), l) >= CAPACITY
    )
    if not lengths:
        return None, counts, None
    l_min = lengths[0][0]
    lw_min = min(l * w for l, w in lengths)
    max_layers = (ceiling - 32) // (4 + 16 * (1 + l_min))
    closest_margin = None
    for d in ((1,) if single else range(1, max_layers + 1)):
        for u in range(1, CAP.bit_length()):
            h = d * u
            top = 1 << u
            room = (ceiling - 32 - 4 * d) // 16 - h
            min_tree = d * (top * (lw_min + 2) - 1)
            if room < d * l_min + 2 or min_tree > CAP:
                break
            for k in range(2, (room - d * l_min) // 2 + 2):
                for a in range(1, CAP.bit_length()):
                    nodes = (k - 1) * (a + 1)
                    l_max = (room - nodes) // d
                    forest = (k - 1) * (3 * (1 << a) - 1) + 1 + (2 << a)
                    max_trials = (CAP - forest - min_tree) // d
                    if l_max < l_min or max_trials < 2:
                        break
                    size_base = 32 + 4 * d + 16 * (h + nodes)
                    raw_base = 2 + h + nodes + 2 * d
                    raw_relaxed = limits.allowed_raw(size_base + 16 * d * l_min)
                    e_relaxed = (raw_relaxed - raw_base) // d
                    if e_relaxed < 0:
                        break
                    if max_trials * compositions(e_relaxed, l_max) < CAPACITY:
                        continue
                    counts["shapes_security_checked"] += 1
                    classification, (lo, hi, bits) = classify_stock(q, h, k, a)
                    counts[classification] += 1
                    threshold = 1 << (bits - 128)
                    gap = threshold - hi if classification == "interval-accept" else lo - threshold
                    # Normalize the minimum certified gap to 512-bit scale.
                    gap512 = gap >> (bits - 512)
                    if closest_margin is None or gap512 < closest_margin["gap_at_512_bits"]:
                        closest_margin = dict(h=h,k=k,a=a,classification=classification,gap_at_512_bits=gap512)
                    if classification != "interval-accept":
                        continue
                    for l, w_min in lengths:
                        if l > l_max:
                            break
                        size = size_base + 16 * d * l
                        if best is not None and size > best["bytes"]:
                            break
                        e_max = (limits.allowed_raw(size) - raw_base) // d
                        if e_max < 0:
                            break
                        bound_words = compositions(e_max, l)
                        w_max = ((CAP - forest) // d - 2 * top + 1) // (top * l + 1)
                        for w in range(w_min, w_max + 1):
                            tree = d * (top * (l * w + 2) - 1)
                            trials = (CAP - forest - tree) // d
                            volume = w**l
                            if trials * bound_words < volume:
                                break
                            counts["radix_terminals"] += 1
                            need = ceildiv(volume, trials)
                            for e in range(min(e_max,(w-1)*l)+1):
                                if compositions(e,l) < need:
                                    continue
                                counts["exact_digit_counts"] += 1
                                words = choose_count(w,l,e)
                                if words < need:
                                    continue
                                signer = tree+forest+d*ceildiv(volume,words)
                                raw = raw_base+d*e
                                calibrated = gas(size,raw+1)
                                assert signer <= CAP and volume >= CAPACITY
                                assert limits.raw is None or raw <= limits.raw
                                assert limits.gas is None or calibrated <= limits.gas
                                row = dict(bytes=size,gas=calibrated,signer=signer,raw=raw,operations=raw+1,
                                           h=h,d=d,u=u,k=k,a=a,z=a,w=w,l=l,target=(w-1)*l-e,deficit=e,
                                           word_count=words,wots_trials=ceildiv(volume,words),
                                           vanilla_risk_interval=dict(lower=lo,upper=hi,bits=bits))
                                counts["feasible_radix_length_pairs_at_current_ceiling"] += 1
                                if best is None or (size,calibrated)<(best["bytes"],best["gas"]):
                                    best = row
                                break
    return best, counts, closest_margin


def run(power, mode, single, ceiling):
    limits = MODES[mode]
    limit = RAW_UNIVERSAL_BYTES if limits.gas is None else limits.gas // 40
    tested = min(limit, ceiling or (5000 if limits.gas is None else limit))
    while True:
        row, counts, margin = search(power, limits, single=single, ceiling=tested)
        if row is not None or tested == limit or ceiling is not None:
            break
        tested = min(2 * tested, limit)
    return dict(signing_queries=1<<power,mode=mode,layers="one" if single else "all",
                signer_cap=CAP,raw_cap=limits.raw,gas_cap=limits.gas,byte_ceiling=tested,
                status="minimum" if row else "infeasible" if tested==limit else "none_through_ceiling",
                winner=row,counts=dict(counts),closest_certified_threshold_gap=margin)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--queries",type=int,choices=(16,20),nargs="+")
    parser.add_argument("--mode",choices=tuple(MODES),nargs="+")
    parser.add_argument("--layers",choices=("all","one"),nargs="+")
    parser.add_argument("--ceiling",type=int,help="optional explicit inclusive byte ceiling")
    parser.add_argument("--study-dir",type=Path,help="directory containing the pinned costs.sage and security.sage")
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    if args.ceiling is not None and args.ceiling < 1:
        parser.error("--ceiling must be positive")
    study_dir = args.study_dir or LOCAL_STUDY
    if not (study_dir / "costs.sage").is_file():
        parser.error("use --study-dir to locate the pinned Sage study sources")
    verify_sources(study_dir)
    results=[]
    for power in args.queries or (16,20):
        for mode in args.mode or MODES:
            for scope in args.layers or ("all","one"):
                result=run(power,mode,scope=="one",args.ceiling)
                results.append(result)
                w=result["winner"]
                print(power,mode,scope,result["status"],None if w is None else w["bytes"],flush=True)
    if args.output:
        args.output.write_bytes((json.dumps(dict(source_sha256=SOURCE_PINS,results=results),indent=2)+"\n").encode())


if __name__ == "__main__":
    main()
