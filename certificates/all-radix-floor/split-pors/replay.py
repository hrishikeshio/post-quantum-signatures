"""Independently check the minimal-byte witnesses and TrackZone1's comparison."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path
import json

WORD = 1 << 128

def count_words(w, length, total):
    coef = [1]+[0]*total
    for _ in range(length):
        new = []
        val = 0
        for i,x in enumerate(coef):
            val += x
            if i >= w:
                val -= coef[i-w]
            new.append(val)
        coef = new
    return coef[total]

@cache
def proof_counts(t,k):
    if t==1 or not k:
        return {0:1}
    peak=1<<((t-1).bit_length()-1)
    left=min(peak,t-peak//2)
    right=t-left
    counts=Counter()
    for i in range(max(0,k-right),min(k,left)+1):
        for spans,n in proof_counts(left,i).items():
            for siblings,r in proof_counts(right,k-i).items():
                counts[spans+siblings+int(i==0 or i==k)] += n*r
    assert sum(counts.values()) == comb(t,k)
    return dict(counts)

def ceil(n, d):
    return -(-n//d)

def kgas(n):
    return 30+6*ceil(28+16*n,32)

def replay(power,k,a,profiles):
    h = sum(u for u,_,_,_ in profiles)
    t = k << a
    dp=[]
    for u,w,length,e in profiles:
        assert u>=1 and w**(length-1)<WORD<=w**length
        target=length*(w-1)-e
        count=count_words(w,length,target)
        attempts=ceil(w**length,count)
        dp.append(dict(height=u,radix=w,length=length,target=target,deficit=e,
            words=count,attempts=attempts,work=(1<<u)*(w*length+2)-1+attempts))
    tree=sum(row["work"] for row in dp)
    tree_gas=sum(42*row["work"]+(kgas(row["length"])-42)*(1<<row["height"]) for row in dp)
    fallback=42*(k-1)*(3*(1<<a)-1)+kgas(k-1)+96*(1<<a)
    counts=proof_counts(t,k)
    start=(k-1)*a-22
    assert start>=min(counts)
    for m in range(start,start+20):
        attempts=ceil(comb(t,k),sum(c for size,c in counts.items() if size<=m))
        if Fraction(42*(3*t-1)+96*attempts+tree_gas,fallback+tree_gas)<Fraction(111,100) or m==start+19:
            break
    size=32+4*len(profiles)+16*(h+sum(z["length"] for z in dp)+k+m)
    raw=1+h+k+m+sum(2+z["deficit"] for z in dp)
    ops=raw+m+5*(t-1).bit_length()+26
    estimate=round(Fraction(361175811518324500+1942041884816754*ops,10**13))
    source_gas=max(40*size,16*size+estimate)
    signer=tree+3*t-1+2*attempts
    values=[comb(j*k,k) for j in range(k+1)]
    bound=Fraction()
    for j in range(k+1):
        bound += Fraction(values[0]*comb(1<<power,j),1<<(h*j))
        values=[y-x for x,y in zip(values,values[1:])]
    normalized=bound*WORD/comb(t,k)
    assert normalized<=1 and signer<=10_000_000 and raw<=450
    return dict(bytes=size,raw=raw,ops=ops,source_gas=source_gas,signer=signer,
        h=h,k=k,a=a,m=m,normalized_risk_upper=str(normalized),layers=dp)

if __name__=="__main__":
    results={}
    root=Path(__file__).resolve().parent
    for power,filename in ((16,"exact16.json"),(20,"full-exact20.json")):
        search=json.loads((root/filename).read_text())
        best=next(row["best"] for row in search["results"] if row["feasible"])
        checked=replay(power,best["k"],best["a"],(best["layer1"],best["layer2"]))
        assert all(best[field]==checked[field] for field in ("bytes","raw","ops","source_gas","signer","m"))
        results[power]=checked
    results["TrackZone1-154"]=replay(20,8,16,((11,22,29,154),(12,22,29,164)))
    print(json.dumps(results,indent=2))
