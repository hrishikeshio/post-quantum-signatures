"""Bound nonuniform PORS+FP profiles under the signing and raw-hash caps."""
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import argparse
import json
import os
import sys

here = Path(__file__).resolve().parent
configured = os.environ.get("PORS_AUDIT_DIR")
locations = (Path(configured).expanduser().resolve(),) if configured else (here.parent / "pors",)
audit_dir = next((directory for directory in locations if (directory / "audit.py").is_file()), None)
if audit_dir is None:
    raise SystemExit("Set PORS_AUDIT_DIR to the existing all-radix PORS certificate directory")
sys.path.insert(0, str(audit_dir))
from audit import (W, V, first_height, hash_gas, insecure, mean_attempt,
                   octopus, wmin)

MAX_BYTES = 3000
MAX_LENGTH = (MAX_BYTES - 32) // 16
TARGET = 2**128

def min_excess(length):
    """Unrestricted compositions and entire signing budget give a lower bound."""
    return next((e for e in range(V+1)
                 if W*comb(e+length-1, length-1) >= wmin(length,"full")**length), V+1)

E_MIN = {length: min_excess(length) for length in range(1, MAX_LENGTH+1)}
FIRST_LENGTH = min(length for length,e in E_MIN.items() if e<=V)
LEAF = min(length*wmin(length,"full")+2 for length in E_MIN)
MAX_HEIGHT = (W//LEAF).bit_length()-1

@cache
def relax(depth, height, lengths, tilt):
    """Lower bound min(sum(tree work + tilt*raw excess)), lengths is an upper bound."""
    if depth == 0:
        return 0 if height == 0 else 2*W
    if height < depth or height > depth*MAX_HEIGHT or lengths < depth*FIRST_LENGTH:
        return 2*W
    if depth == 1:
        return min((1<<height)*(l*wmin(l,"full")+2)-1 + wmin(l,"full") +
                   tilt*E_MIN[l] for l in range(FIRST_LENGTH,lengths+1))
    return min(
        (1<<u)*(l*wmin(l,"full")+2)-1 + wmin(l,"full") + tilt*E_MIN[l] +
        relax(depth-1,height-u,lengths-l,tilt)
        for u in range(max(1,height-(depth-1)*MAX_HEIGHT), min(MAX_HEIGHT,height-depth+1)+1)
        for l in range(FIRST_LENGTH,lengths-(depth-1)*FIRST_LENGTH+1)
    )

def geometry(logq, ceiling, skip_fixed=True):
    q = 1 << logq
    counts = Counter()
    rows = []
    for k in range(1, MAX_LENGTH+1):
        for a in range(1, 23):
            t = k<<a
            start = (k-1)*a-22
            if 3*t+1>W or 32+16*(k+max(0,start))>ceiling:
                break
            if skip_fixed and logq==20 and (k,a)==(8,16):
                continue
            hmin = first_height(q,k,a)
            assert hmin == 1 or insecure(q,hmin-1,k,a)
            for d in range(1, (ceiling-32-16*(hmin+k+max(0,start)))//(4+16*FIRST_LENGTH)+1):
                for h in range(max(hmin,d), d*MAX_HEIGHT+1):
                    lmax = (ceiling-32-4*d)//16-h-k-max(0,start)
                    available = W-3*t-1
                    if lmax<d*FIRST_LENGTH or relax(d,h,lmax,0)>available:
                        continue
                    counts["coarse_geometry"] += 1
                    sizes = octopus(t,k)
                    if start<min(sizes):
                        counts["undefined_chooser"] += 1
                        continue
                    for m in range(max(start,min(sizes)),start+20):
                        lmax = (ceiling-32-4*d)//16-h-k-m
                        raw = V-1-h-k-m-2*d
                        forest = 3*t-1+2*mean_attempt(t,k,m)
                        b = W-forest
                        if lmax<d*FIRST_LENGTH or raw<0 or relax(d,h,lmax,0)>b:
                            continue
                        if any(relax(d,h,lmax,tilt)>b+tilt*raw for tilt in (5000,20000,80000,300000)):
                            continue
                        counts["post_relax_cutoffs"] += 1
                        rows.append((h,d,k,a,m,lmax,raw,b))
    return counts, rows

if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("logq", type=int, choices=(16,20))
    ap.add_argument("ceiling", type=int)
    ap.add_argument("--include-fixed", action="store_true")
    args=ap.parse_args()
    if not 0 < args.ceiling <= MAX_BYTES:
        ap.error(f'ceiling must be in 1..{MAX_BYTES}')
    counts, rows = geometry(args.logq,args.ceiling,not args.include_fixed)
    print(json.dumps({"logq":args.logq,"ceiling":args.ceiling,"counts":counts,"rows":rows},indent=2))
