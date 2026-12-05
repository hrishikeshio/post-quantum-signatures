"""Solve surviving nonuniform two-layer PORS+FP bands with the exact chooser."""
from bisect import bisect_left, bisect_right
from functools import cache
from math import comb
import argparse
import json
from pathlib import Path
from search import W, TARGET, MAX_LENGTH
from audit import ceildiv, hash_gas, mean_attempt, unclipped_risk, wmin, word_count

@cache
def layers(h,length,raw,budget):
    floor = wmin(length,"full")
    base = 1<<h
    results = []
    for w in range(floor,(budget+1-2*base)//(base*length)+1):
        tree = base*(w*length+2)-1
        available = budget-tree
        if available<w:
            break
        limit = min(raw,length*(w-1))
        domain = w**length
        if available*comb(raw+length-1,length-1)<domain:
            break
        if available*comb(limit+length-1,length-1)<domain:
            continue
        for e in range(0,limit+1):
            if available*comb(e+length-1,length-1)<domain:
                continue
            n = word_count(length,w,e)
            if n and (cost:=tree+ceildiv(domain,n))<=budget:
                results.append((cost,e,w))
    return sorted(results)

@cache
def threshold(k,a,m):
    t = k<<a
    forest = 42*(k-1)*(3*(1<<a)-1)+hash_gas(k-1)+96*(1<<a)
    return 100*(42*(3*t-1)+96*mean_attempt(t,k,m))-111*forest

def rounded_execution(ops):
    q,r = divmod(361175811518324500+1942041884816754*ops,10**13)
    return q + (2*r>10**13 or (2*r==10**13 and q%2==1))

def witnesses(q,row):
    h,d,k,a,m,lmax,raw,budget = row
    if d!=2:
        raise ValueError(f"unsupported residual depth {d}")
    start = (k-1)*a-22
    floor = threshold(k,a,m) if m<start+19 else -1
    ceil = threshold(k,a,m-1) if m>start else 11*hash_gas(MAX_LENGTH)*W
    risk_n,risk_d = unclipped_risk(1<<q,h,k,a)
    found=[]
    scans=0
    for u in range(1,h//2+1):
        v=h-u
        for ell in range(1,lmax):
            w1=wmin(ell,"full")
            t1 = (1<<u)*(ell*w1+2)-1+w1
            if t1>=budget:
                continue
            for j in range(ell if u==v else 1,lmax-ell+1):
                w2=wmin(j,"full")
                t2 = (1<<v)*(j*w2+2)-1+w2
                if t1+t2>budget:
                    continue
                shift=(hash_gas(ell)-42)*(1<<u)+(hash_gas(j)-42)*(1<<v)
                low=max(0,(floor-11*shift)//462+1)
                high=min(budget,(ceil-11*shift)//462)
                if high<low or t1+t2>high:
                    continue
                left=layers(u,ell,raw,high-t2)
                right=layers(v,j,raw,high-t1)
                if not left or not right:
                    continue
                costs=[r[0] for r in right]
                scans+=len(left)
                for work1,e1,w1 in left:
                    low2=bisect_left(costs, low-work1)
                    high2=bisect_right(costs, high-work1)
                    for i in range(low2,high2):
                        work2,e2,w2=right[i]
                        if e1+e2>raw:
                            continue
                        b=40+16*(h+k+m+ell+j)
                        sign=work1+work2+W-budget
                        hashes=1+h+k+m+4+e1+e2
                        ops=hashes+m+5*((k<<a)-1).bit_length()+26
                        found.append(dict(bytes=b, signer=sign, raw=hashes, source_gas=max(40*b,16*b+rounded_execution(ops)),
                            ops=ops, h=h, k=k, a=a, m=m, layer1=(u,w1,ell,e1), layer2=(v,w2,j,e2),
                            secure_upper=risk_n<<128<=risk_d))
    return scans,found

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("screen",type=Path)
    args=ap.parse_args()
    data=json.loads(args.screen.read_text())
    results=[]
    for row in data["rows"]:
        scans,found=witnesses(data["logq"],row)
        results.append(dict(row=row, scans=scans, feasible=len(found),
             best=min(found,key=lambda x: (x["bytes"],x["source_gas"],x["signer"])) if found else None))
    data["results"]=results
    del data["rows"]
    print(json.dumps(data,indent=2))

if __name__=="__main__":
    main()
