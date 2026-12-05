"""Exhaust the full-word FORS+C EIP-7623 gas objective, in exact integers.

No radius of radices or cap on WOTS/FORS attempts is assumed beyond the
10,000,000 expected signing hashes. The default search has no verifier cap.
Each gas model is independently optimized over z=a and over z>=a.
"""
import argparse
import json
from functools import cache
from math import comb
from pathlib import Path

from audit_fors import CAP, CAPACITY, UNIT, Witness, choose_count, minimum_radix
from audit_fors import precise_required_z, unground_security_lower


# Both decimal calibration coefficients as published in the pinned Sage source.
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


@cache
def ways(e, l):
    return comb(e+l-1, l-1)


def min_deficit(w, l, bound, attempts, count_stats):
    """Return the first admissible e, or None. Exact count needs no unimodality."""
    target = (w**l + attempts-1)//attempts
    hi = min(bound, (w-1)*l)
    if hi < 0 or ways(hi, l) < target:
        return None
    # Count of *unbounded* nonnegative compositions is monotone in e.
    lo = -1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if ways(mid, l) >= target:
            hi = mid
        else:
            lo = mid
    for e in range(hi, min(bound,(w-1)*l)+1):
        count_stats[0] += 1
        nu = choose_count(w,l,e)
        if nu >= target:
            return e, (w**l+nu-1)//nu
    return None


def verify_witness(row, q):
    b,h,d,k,a,z,w,l,s,sign,verify = row
    assert d >= 1 and h%d == 0 and k >= 2 and a >= 1 and z >= a
    assert w >= 2 and l >= 1 and w**l >= CAPACITY and 0 <= s <= (w-1)*l
    e = (w-1)*l - s
    nu = choose_count(w,l,e)
    assert nu > 0
    assert precise_required_z(q,h,k,a) <= z
    assert b == 32+4*d+16*((k-1)*(a+1)+h+d*l)
    assert verify == 2+h+(k-1)*(a+1)+d*(e+2)
    assert sign == d*((1<<(h//d))*(l*w+2)-1+(w**l+nu-1)//nu)+(k-1)*(3*(1<<a)-1)+1+2*(1<<z)
    assert sign <= CAP


def search(logq, ceiling, hash_cap, min_layers=1):
    q = 1<<logq
    max_bytes = ceiling//40
    # Short coefficients and raw H are a lower bound on all four gas models.
    most_hashes = max_hashes(ceiling,0,True)
    if hash_cap is not None:
        most_hashes = min(most_hashes,hash_cap)
    lengths = []
    for l in range(1,max_bytes//16+1):
        w = minimum_radix(l,False)
        if w**l <= CAP*ways(most_hashes,l):
            lengths.append((l,w))
    min_lw = min(l*w for l,w in lengths)
    stats = dict(cost_shapes=0, security_shapes=0, radix_shapes=0, passing_radices=0)
    counted = [0]
    minima = {}
    for d in range(min_layers,(max_bytes-32)//36+1):
        for u in range(1,23):
            h = d*u
            room = (max_bytes-32-4*d)//16-h
            if room <= d:
                continue
            tree_low = d*((1<<u)*(min_lw+2)-1)
            for k in range(2,(room-d)//2+2):
                for a in range(1,23):
                    f = (k-1)*(a+1)
                    max_l = (room-f)//d
                    if max_l < 1:
                        break
                    fixed = (k-1)*(3*(1<<a)-1)+1
                    free = CAP-fixed-tree_low-d
                    if free < 2*(1<<a):
                        break
                    max_z = (free//2).bit_length()-1
                    base_size = 32+4*d+16*(h+f)
                    Hmax = min(most_hashes,max_hashes(ceiling,base_size+16*d,True))
                    v = (Hmax-2-h-f)//d-2
                    if v < 0:
                        break
                    attempts = (CAP-fixed-tree_low-2*(1<<a))//d
                    if attempts*ways(v,max_l) < CAPACITY:
                        continue
                    stats['cost_shapes'] += 1
                    lower = unground_security_lower(q,h,k,a)
                    if lower*CAPACITY > (UNIT<<max_z):
                        continue
                    z = precise_required_z(q,h,k,a)
                    if z > max_z:
                        continue
                    stats['security_shapes'] += 1
                    for l,w_min in lengths:
                        if l > max_l:
                            break
                        size = base_size+16*d*l
                        Hmax = min(most_hashes,max_hashes(ceiling,size,True))
                        D = (Hmax-2-h-f)//d-2
                        if D < 0:
                            break
                        w = w_min
                        while True:
                            tree = d*((1<<u)*(l*w+2)-1)
                            left = CAP-tree-fixed-2*(1<<z)
                            if left < d or w**l > (left//d)*ways(D,l):
                                break
                            stats['radix_shapes'] += 1
                            ok = min_deficit(w,l,D,left//d,counted)
                            if ok is not None:
                                e,work = ok
                                row = Witness(size,h,d,k,a,z,w,l,(w-1)*l-e,tree+fixed+2*(1<<z)+d*work,2+h+f+d*(e+2))
                                stats['passing_radices'] += 1
                                for label in (('free','fixed') if z==a else ('free',)):
                                    for name,extra in [('study',1),('simplified',0)]:
                                        for short in (False,True):
                                            value = gas(size,row.verification+extra,short)
                                            key = label+('_short_' if short else '_')+name
                                            if value <= ceiling and (key not in minima or (value,row)<minima[key]):
                                                minima[key] = value,row
                            w += 1
    stats['exact_digit_counts'] = counted[0]
    if len(minima)!=8:
        raise ValueError('A trial gas ceiling must admit an incumbent for each objective')
    for value,row in minima.values():
        verify_witness(row,q)
    result = dict(logq=logq,gas_ceiling=ceiling,hash_cap=hash_cap,min_layers=min_layers,stats=stats,
                  minima={k:dict(gas=v,witness=w._asdict(),ops=w.verification+(k.endswith('study'))) for k,(v,w) in sorted(minima.items())})
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('logq',type=int,choices=(16,20))
    parser.add_argument('--ceiling',type=int)
    parser.add_argument('--hash-cap',type=int)
    parser.add_argument('--min-layers',type=int,choices=(1,2),default=1)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    result=search(args.logq,args.ceiling or {16:136500,20:155500}[args.logq],args.hash_cap,args.min_layers)
    data=json.dumps(result,indent=2)+'\n'
    if args.output: args.output.write_text(data,encoding='utf-8')
    print(data,end='')
