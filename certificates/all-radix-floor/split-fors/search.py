"""Exhaustive lower screen for nonuniform FORS+C below the PORS floors."""

import argparse
from collections import Counter
from functools import cache
import json
import os
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
DEFAULT_PORS = HERE.parent/'split-pors/search.py'
if not DEFAULT_PORS.is_file():
    DEFAULT_PORS = HERE.parent/'split-global/search.py'
DEFAULT_STOCK = HERE.parent/'stock-fors-filter/search.py'
if not DEFAULT_STOCK.is_file():
    DEFAULT_STOCK = HERE.parents[1]/'allradix/public-copy/certificates/all-radix-floor/stock-fors-filter/search.py'
PORS = runpy.run_path(os.environ.get('SPLIT_PORS_SEARCH', str(DEFAULT_PORS)))
STOCK = runpy.run_path(os.environ.get('STOCK_FORS_SEARCH', str(DEFAULT_STOCK)))
W, V = PORS['W'], PORS['V']
ELL, U = PORS['FIRST_LENGTH'], PORS['MAX_HEIGHT']
relax = PORS['relax']


@cache
def passes(q, h, k, a, z):
    if z is None:
        return STOCK['classify_stock'](q, h, k, a)[0] == 'interval-accept'
    for precision in (512, 768, 1024, 1536):
        low, high, _ = STOCK['full_risk_interval'](q, h, k-1, a, precision)
        threshold = 1 << (precision-128+z)
        if low > threshold:
            return False
        if high <= threshold:
            return True
    raise ValueError(f'Unclassified risk: {q,h,k,a,z}')


def screen(power, ceiling, mode):
    q = 1 << power
    counts = Counter()
    residual = []
    excluded_secure = []
    for d in range(1, (ceiling-32)//(4+16*(1+ELL))+1):
        for h in range(d, d*U+1):
            room = (ceiling-32-4*d)//16-h
            if room < d*ELL:
                continue
            for k in range(1, (room-d*ELL)//2+2):
                for a in range(1, 23):
                    nodes = (k-1)*(a+1)
                    lmax, raw = room-nodes, V-2-h-nodes-2*d
                    base = (k-1)*(3*(1<<a)-1)+1
                    budget = W-base-(2<<a)
                    if lmax<d*ELL or raw<0 or budget<0:
                        break
                    if relax(d,h,lmax,0)>budget:
                        break
                    counts['signer_geometry'] += 1
                    if mode in ('stock','fixed'):
                        z = a
                        if not passes(q,h,k,a,None if mode=='stock' else z):
                            continue
                    else:
                        # Find the smallest accepted z, since higher z only increases signing work.
                        start, end = a, ((W-base-relax(d,h,lmax,0))//2).bit_length()-1
                        if not passes(q,h,k,a,end):
                            continue
                        while start<end:
                            mid = (start+end)//2
                            if passes(q,h,k,a,mid):
                                end = mid
                            else:
                                start = mid+1
                        z = start
                        budget = W-base-(2<<z)
                    counts['secure_geometry'] += 1
                    row = dict(h=h,d=d,k=k,a=a,z=z,lmax=lmax,raw=raw,budget=budget)
                    for tilt in (5000,20000,80000,300000):
                        bound = relax(d,h,lmax,tilt)
                        cap = budget+tilt*raw
                        if bound>cap:
                            excluded_secure.append(dict(row,tilt=tilt,lower=bound,upper=cap))
                            break
                    else:
                        residual.append(row)
    return dict(mode=mode,power=power,ceiling=ceiling,counts=counts,excluded_secure=excluded_secure,residual=residual)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('power', type=int, choices=(16,20))
    parser.add_argument('ceiling', type=int)
    parser.add_argument('mode', choices=('stock','fixed','effective'))
    args = parser.parse_args()
    if not 0<args.ceiling<=PORS['MAX_BYTES']:
        parser.error('ceiling is outside the precomputed length bound')
    print(json.dumps(screen(args.power,args.ceiling,args.mode),indent=2))


if __name__ == '__main__':
    main()
