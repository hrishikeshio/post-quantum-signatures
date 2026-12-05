"""Independently bound witness risks and replay all strict-improvement searches."""

from fractions import Fraction
from functools import cache
import json
from math import comb

from search import (
    CAP, CAPACITY, HERE, MODES, ceildiv, choose_count, full_risk_interval,
    gas, pow_directed, run,
)


def positive_risk_interval(q, h, k, a, bits=512):
    """Use positive terms and bound the omitted binomial mass geometrically."""
    scale, H, A = 1 << bits, 1 << h, 1 << a
    initial = scale - scale // H
    mass_lo = pow_directed(initial, q, scale, upward=False)
    mass_hi = pow_directed(initial, q, scale, upward=True)
    hit_lo = hit_hi = lo = hi = 0
    threshold = scale // CAPACITY
    for r in range(1, q + 1):
        den, num = r * (H-1), q-r+1
        mass_lo = mass_lo * num // den
        mass_hi = ceildiv(mass_hi * num, den)
        hit_lo += (scale-hit_lo)//A
        hit_hi += ceildiv(scale-hit_hi,A)
        lo += mass_lo * pow_directed(hit_lo, k, scale, upward=False)//scale
        hi += ceildiv(mass_hi * pow_directed(hit_hi, k, scale, upward=True),scale)
        ratio_den, ratio_num = (r+1)*(H-1), q-r
        if ratio_num < ratio_den:
            # Every following mass ratio is at most ratio_num/ratio_den.
            tail = ceildiv(mass_hi*ratio_num,ratio_den-ratio_num)
            if tail < threshold >> 32:
                return lo, hi+tail
    return lo, hi


def check_small_risk_cases():
    for q in (1,2,7,16):
        for h in (1,3,5):
            for k in (2,4,7):
                for a in (1,3,8):
                    p = Fraction(1,1<<h)
                    miss = 1-Fraction(1,1<<a)
                    exact = sum(comb(q,r)*p**r*(1-p)**(q-r)*(1-miss**r)**k for r in range(q+1))
                    lo,hi,bits = full_risk_interval(q,h,k,a,512)
                    assert lo <= exact * (1<<bits) <= hi
                    lo,hi = positive_risk_interval(q,h,k,a)
                    assert lo <= exact * (1<<512) <= hi


@cache
def bounded_digit_counts(radix, length, deficit):
    counts = [1] + [0] * deficit
    for _ in range(length):
        extended = []
        window = 0
        for e, count in enumerate(counts):
            window += count
            if e >= radix:
                window -= counts[e-radix]
            extended.append(window)
        counts = extended
    return tuple(counts)


def verify_row(record):
    w = record["winner"]
    d,u,k,a,l,radix,e = (w[n] for n in ("d","u","k","a","l","w","deficit"))
    nodes = (k-1)*(a+1)
    volume = radix**l
    dp = bounded_digit_counts(radix,l,e)
    words = dp[-1]
    assert words==choose_count(radix,l,e)
    sign = d*((1<<u)*(l*radix+2)-1+ceildiv(volume,words))+(k-1)*(3*(1<<a)-1)+1+2*(1<<a)
    size = 32+4*d+16*(d*u+nodes+d*l)
    raw = 2+d*u+nodes+d*(e+2)
    assert w["h"]==d*u and w["z"]==a and volume>=CAPACITY and words==w["word_count"]
    assert w["target"]==(radix-1)*l-e and w["wots_trials"]==ceildiv(volume,words)
    assert (size,sign,raw,gas(size,raw+1))==(w["bytes"],w["signer"],w["raw"],w["gas"])
    lim = MODES[record["mode"]]
    assert sign<=CAP and (lim.raw is None or raw<=lim.raw) and (lim.gas is None or w["gas"]<=lim.gas)
    available = (CAP - d*((1<<u)*(l*radix+2)-1) - ((k-1)*(3*(1<<a)-1)+1+2*(1<<a)))//d
    assert all(count*available < volume for count in dp[:-1])
    assert record["layers"]=="all" or d==1
    lo,hi = positive_risk_interval(record["signing_queries"],w["h"],k,a)
    exact = w["vanilla_risk_interval"]
    assert hi <= 1<<384
    assert Fraction(lo,1<<512) <= Fraction(exact["upper"],1<<exact["bits"])
    assert Fraction(exact["lower"],1<<exact["bits"]) <= Fraction(hi,1<<512)
    return lo,hi


def main():
    check_small_risk_cases()
    results=json.loads((HERE/"results.json").read_bytes())["results"]
    checks=[]
    for r in results:
        lo,hi=verify_row(r)
        limit=r["winner"]["bytes"]-1
        strict=run(r["signing_queries"].bit_length()-1,r["mode"],r["layers"]=="one",limit)
        assert strict["winner"] is None
        assert r["closest_certified_threshold_gap"]["gap_at_512_bits"] > 1<<356
        checks.append(dict(signing_queries=r["signing_queries"],mode=r["mode"],layers=r["layers"],
                           strict_exclusion_ceiling=limit,strict_counts=strict["counts"],
                           direct_witness_risk=dict(lower=lo,upper=hi,bits=512)))
    (HERE/"verification.json").write_bytes((json.dumps(checks,indent=2)+"\n").encode())
    print(f"{len(checks)} witnesses verified by positive binomial sums and bounded-digit DP; all strict-improvement replays empty")


if __name__=="__main__":
    main()
