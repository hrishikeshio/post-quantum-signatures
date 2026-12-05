"""Independently verify every secure excluded cell and its tilted work bound."""

import argparse
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
import json


SCALE = 1 << 384
CAPACITY = 1 << 128
WORK = 10_000_000
RAW = 450


def ceildiv(n, d):
    return -(-n // d)


def dyadic_power(value, exponent, quotient):
    acc = SCALE
    while exponent:
        if exponent & 1:
            acc = quotient(acc * value, SCALE)
        value = quotient(value * value, SCALE)
        exponent >>= 1
    return acc


@cache
def interval(q, h, k, a):
    slots, trees = 1 << h, 1 << a
    start = SCALE - SCALE//slots
    miss = SCALE - SCALE//trees
    lower_mass = dyadic_power(start,q,int.__floordiv__)
    upper_mass = dyadic_power(start,q,ceildiv)
    lower_miss = upper_miss = SCALE
    lower = upper = 0
    tail_term = Fraction(1)
    for r in range(q+1):
        lo_hit = dyadic_power(SCALE-upper_miss,k,int.__floordiv__)
        hi_hit = dyadic_power(SCALE-lower_miss,k,ceildiv)
        lower += lower_mass*lo_hit//SCALE
        upper += ceildiv(upper_mass*hi_hit,SCALE)
        if r == q:
            return lower,upper
        tail_term *= Fraction(q-r,(r+1)*slots)
        ratio = Fraction(q-r-1,(r+2)*slots)
        if ratio<1:
            tail = tail_term/(1-ratio)
            if tail < Fraction(1,1<<230):
                return lower,upper+ceildiv(SCALE*tail.numerator,tail.denominator)
        denominator = (r+1)*(slots-1)
        lower_mass = lower_mass*(q-r)//denominator
        upper_mass = ceildiv(upper_mass*(q-r),denominator)
        lower_miss = lower_miss*miss//SCALE
        upper_miss = ceildiv(upper_miss*miss,SCALE)


@cache
def layer_constants(length):
    low, high = 1, 2 ** ceildiv(128,length)
    while high-low>1:
        mid = (low+high)//2
        if mid**length>=CAPACITY:
            high = mid
        else:
            low = mid
    domain = high**length
    excess = next((e for e in range(RAW+1) if WORK*comb(e+length-1,length-1)>=domain),RAW+1)
    return high,excess


def explicit_bound(row):
    h,d,lengths,tilt = (row[key] for key in ('h','d','lmax','tilt'))
    assert d == 2
    domain_lengths = [l for l in range(1, lengths+1) if layer_constants(l)[1]<=RAW]
    height_cap = ((WORK+1)//min(l*layer_constants(l)[0]+2 for l in range(1,186))).bit_length()-1

    def cost(u,l):
        w,e = layer_constants(l)
        return (1<<u)*(l*w+2)-1+w+tilt*e

    return min(cost(u,l)+cost(h-u,m)
               for u in range(1,h) if u<=height_cap and h-u<=height_cap
               for l in domain_lengths for m in domain_lengths if l+m<=lengths)


def verify(path):
    report = json.loads(path.read_text())
    rows = report['excluded_secure']
    assert not report['residual']
    assert report['counts'].get('secure_geometry',0) == len(rows)
    for row in rows:
        low, high = interval(1<<report['power'],row['h'],row['k']-1,row['a'])
        threshold = SCALE*2**row['z']//CAPACITY
        assert high <= threshold
        if report['mode']=='effective' and row['z']>row['a']:
            assert threshold//2 < low
        assert row['lower'] == explicit_bound(row) > row['upper']
    return len(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('reports', type=Path, nargs='+')
    args = parser.parse_args()
    for path in args.reports:
        print(f'{path.name}: {verify(path)} secure rows checked, no residuals')


if __name__ == '__main__':
    main()
