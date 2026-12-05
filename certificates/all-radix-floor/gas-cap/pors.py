"""Minimize full-word PORS bytes with two hash caps and a fixed gas ceiling."""
from collections import Counter
from math import comb
from pathlib import Path
import argparse
import json
import sys

here=Path(__file__).resolve().parent
support = here.parent / "pors"
if not (support / "min_gas.py").is_file():
    support = here.parents[1] / "all-radix-gas/pors"
sys.path.insert(0, str(support))
import min_gas
p=min_gas.p
G=189168

def interval(d,u,k,a,l,m,start):
    t=k<<a
    tree_adjust=(p.hash_gas(l)-42)*(d<<u)
    fors=42*(k-1)*(3*(1<<a)-1)+p.hash_gas(k-1)+96*(1<<a)
    def gap(j):
        return 100*(42*(3*t-1)+96*p.mean_attempt(t,k,j))-111*fors-11*tree_adjust
    low=0 if m==start+19 else max(0,gap(m)//462+1)
    high=p.W-(3*t-1)-2*p.mean_attempt(t,k,m)
    if m>start:
        high=min(high,gap(m-1)//462)
    return low,high

def search(power,single,bound,min_layers=1):
    q=1<<power
    stats=Counter()
    winner=None
    for k in range(1,bound//16+1):
        for a in range(1,23):
            t=k<<a
            start=max(0,(k-1)*a-22)
            if 3*t>p.W or 32+16*(k+start)>=bound:
                break
            h0=p.first_height(q,k,a)
            dmax=(bound-33-16*(h0+k+start))//20
            for d in range(min_layers,min(dmax,1 if single else dmax)+1):
                for u in range(max(1,p.ceildiv(h0,d)),23):
                    h=d*u
                    n=d<<u
                    if n*130-d+3*t>p.W:
                        break
                    lmax=((bound-33-4*d)//16-h-k-start)//d
                    if lmax<1:
                        break
                    for l in range(1,lmax+1):
                        w0=p.wmin(l,"full")
                        base=n*(l*w0+2)-d
                        if base+d*w0+3*t>p.W:
                            continue
                        emax=min_gas.dcaps(G,h,d,k,a,l,start,"sage")
                        if emax<0 or w0**l > ((p.W-base-(3*t-1))//d)*comb(emax+l-1,l-1):
                            continue
                        if start<min(p.octopus(t,k)):
                            continue
                        if not min_gas.secure(q,h,k,a):
                            continue
                        mmax=min(start+19,(bound-33-4*d)//16-h-k-d*l)
                        for m in range(start,mmax+1):
                            b=32+4*d+16*(h+k+m+d*l)
                            if b>=bound:
                                break
                            emax=min_gas.dcaps(G,h,d,k,a,l,m,"sage")
                            if emax<0:
                                break
                            lo,hi=interval(d,u,k,a,l,m,start)
                            if max(base+d*w0,lo)>hi:
                                continue
                            ways=comb(emax+l-1,l-1)
                            upper=(hi+d-2*n)//(n*l+d)
                            for w in range(w0,upper+1):
                                tree=n*(l*w+2)-d
                                volume=w**l
                                room=(hi-tree)//d
                                if volume>room*ways:
                                    break
                                stats["radices"]+=1
                                for e in range(min(emax,(w-1)*l)+1):
                                    count=p.word_count(l,w,e)
                                    if count == 0 or volume>room*count:
                                        continue
                                    tries=p.ceildiv(volume,count)
                                    if tree+d*tries<lo:
                                        continue
                                    s=(w-1)*l-e
                                    size,sign,verify,cutoff=p.resolve(q,h,d,k,a,w,l,s)
                                    gas=min_gas.score(size,verify,k,a,cutoff,"sage")
                                    assert (size,cutoff)==(b,m) and sign<=p.W and verify<=450 and gas<=G
                                    winner=dict(bytes=b,signing_hashes=sign,verifier_hashes=verify,gas=gas,
                                                h=h,d=d,k=k,a=a,w=w,l=l,target=s,m=m)
                                    bound=b
                                    print("incumbent",power,single,winner,flush=True)
                                    break
                                if winner is not None and b==bound:
                                    break
    print(dict(stats),flush=True)
    return winner

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("p",type=int,choices=(16,20))
    ap.add_argument("mode",choices=("all","single","hypertree"))
    ap.add_argument("--strict",type=int)
    args=ap.parse_args()
    one=args.mode=="single"
    bound=args.strict or (4730 if args.mode=="hypertree" else 2981 if args.p==16 else 4730 if one else 4009)
    witness=search(args.p,one,bound,2 if args.mode=="hypertree" else 1)
    result=dict(logq=args.p,mode=args.mode,strict_limit=bound,gas_ceiling=G,witness=witness)
    file=here/f"pors-{args.p}-{args.mode}{'-strict' if args.strict else ''}.json"
    file.write_text(json.dumps(result,indent=2)+"\n")
