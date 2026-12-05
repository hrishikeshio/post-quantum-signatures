"""Exhaustive integer PORS+FP gas search under both challenge hash caps."""
import argparse
import hashlib
import json
import os
from bisect import bisect_right
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
# In the published layout this file lives in certificates/all-radix-gas/pors.
known=here.parents[1]/'all-radix-floor/pors/audit.py'
if not known.is_file():
    known=here.parents[1]/'allradix/public-copy/certificates/all-radix-floor/pors/audit.py'
audit_path=Path(os.environ.get('PORS_AUDIT_SOURCE',str(known))).resolve()
audit_hash='b7e202fccd3dd565cf4b878fda26d710e6d42de586788cd7750a29f5a42ddfda'
if hashlib.sha256(audit_path.read_bytes()).hexdigest()!=audit_hash:
    raise RuntimeError('The pinned PORS audit module has different bytes')
sys.path.insert(0,str(audit_path.parent))
import audit as p

# Both coefficients as the exact published decimal rationals; no half-integer
# arises in the operative range (also checked against the upstream float).
DEN=100_000_000_000_000
INTERCEPT=3_611_758_115_183_245_000
PER_OP=19_420_418_848_167_540
def exec_gas(ops):
    n=INTERCEPT+PER_OP*ops
    q,r=divmod(n,DEN)
    return q+(2*r>DEN or (2*r==DEN and q%2))
EG=[exec_gas(i) for i in range(5000)]
assert all(x==round(36117.58115183245+194.2041884816754*i) for i,x in enumerate(EG))
def short_gas(ops):
    q,r=divmod(36_117_580+194_204*ops,1000)
    return q+(2*r>1000 or (2*r==1000 and q%2))
SHORT=[short_gas(i) for i in range(len(EG))]

@cache
def score(size,hashes,k,a,m,model):
    extra=(m+5*((k-1).bit_length()+a)+26) if model=='sage' else 0
    return max(40*size,16*size+(SHORT if model=='headline' else EG)[hashes+extra])

def dcaps(target,h,d,k,a,l,m,model):
    b=32+4*d+16*(h+d*l+k+m)
    if 40*b>target: return -1
    extra=m+5*((k-1).bit_length()+a)+26 if model=='sage' else 0
    ops=bisect_right(SHORT if model=='headline' else EG,target-16*b)-1
    return (min(p.V,ops-extra)-1-h-k-m)//d-2

def witness(q,h,d,k,a,l,w,D,model):
    S=(w-1)*l-D
    b,s,v,m=p.resolve(q,h,d,k,a,w,l,S)
    return (score(b,v,k,a,m,model),b,s,v,m,(h,d,k,a,w,l,S))

def secure(q,h,k,a):
    n,d=p.unclipped_risk(q,h,k,a)
    if n*(1<<128)<=d: return True
    if p.clipping_still_insecure(q,h,k,a) or p.insecure(q,h,k,a): return False
    raise ValueError(('ambiguous clipped risk',q,h,k,a))

def improvements(logq,model,best,min_d=1,verbose=False):
    """Enumerate all admissible integers that could strictly beat the incumbent."""
    q=1<<logq
    initial_limit=(best[0]-1)//40
    stats=Counter()
    for k in range(1,initial_limit//16+1):
        for a in range(1,23):
            t=k<<a
            start=(k-1)*a-22
            # Every subset has a nonnegative authentication size. The pinned
            # study raises on a starting threshold below its supported range.
            if start<0: continue
            slim=(best[0]-1)//40
            if 3*t>p.W or 32+16*(k+start)>slim:break
            h0=p.first_height(q,k,a)
            for d in range(min_d,(slim-32-16*(h0+k+start))//20+1):
                umin=max(1,p.ceildiv(h0,d))
                for u in range(umin,22):
                    h=d*u
                    last=((best[0]-1)//40-32-4*d-16*(h+k+start))//(16*d)
                    if last<1:break
                    n=d<<u
                    for l in range(1,last+1):
                        limit=best[0]-1
                        D=dcaps(limit,h,d,k,a,l,start,model)
                        if D<0: continue
                        W=p.wmin(l,'full')
                        nodes=n*(l*W+2)-d
                        fixed=nodes+3*t-1
                        room=(p.W-fixed-2)//d
                        if room<W or W**l>room*comb(D+l-1,l-1):continue
                        stats['base']+=1
                        if verbose: print('base',h,d,k,a,l,W,D,flush=True)
                        greatest=min(start+19,(limit//40-32-4*d)//16-h-d*l-k)
                        while greatest>=start and dcaps(limit,h,d,k,a,l,greatest,model)<0:
                            greatest-=1
                        if greatest<start: continue
                        # Lower-bound signing cost using the largest threshold
                        # allowed by gas. Smaller thresholds need at least as many draws.
                        if start<min(p.octopus(t,k)):continue
                        attempts=p.mean_attempt(t,k,greatest)
                        room=(p.W-fixed-2*attempts)//d
                        if room<W:continue
                        mlo=start
                        while mlo<=greatest and fixed+d*W+2*p.mean_attempt(t,k,mlo)>p.W:
                            mlo+=1
                        if mlo>greatest:continue
                        D=dcaps(limit,h,d,k,a,l,mlo,model)
                        if D<0:continue
                        # The monotone gas upper bound on affordable tree work
                        # gives a second necessary lower bound on m using the
                        # study's stop condition. The last cutoff is forced.
                        gas_fors=42*(k-1)*(3*(1<<a)-1)+p.hash_gas(k-1)+96*(1<<a)
                        while mlo<=greatest and mlo<start+19:
                            A=p.mean_attempt(t,k,mlo)
                            max_tree=p.W-(3*t-1)-2*A
                            gtree=42*max_tree+(p.hash_gas(l)-42)*n
                            if 100*(42*(3*t-1)+96*A)<111*gas_fors+11*gtree:break
                            mlo+=1
                        if mlo>greatest:continue
                        D=dcaps(limit,h,d,k,a,l,mlo,model)
                        if D<0:continue
                        volume=comb(D+l-1,l-1)
                        for w in range(W,(p.W+2*d)//(n*l)+1):
                            tree=n*(l*w+2)-d
                            maxaw=(p.W-tree-(3*t-1)-2*attempts)//d
                            wordspace=w**l
                            if maxaw<w or wordspace>maxaw*volume:break
                            stats['radices']+=1
                            # Reflection preserves the word count, signer, and chooser,
                            # reducing verifier work when D exceeds the middle.
                            cap=min(D,(w-1)*l//2)
                            for delta in range(cap+1):
                                if wordspace>maxaw*comb(delta+l-1,l-1):continue
                                count=p.word_count(l,w,delta)
                                if wordspace>maxaw*count:continue
                                row=witness(q,h,d,k,a,l,w,delta,model)
                                stats['exact']+=1
                                if row[0]>=best[0] or row[2]>p.W or row[3]>p.V:continue
                                if not secure(q,h,k,a):
                                    stats['insecure']+=1
                                    continue
                                best=row
                                print('improved',logq,model,best,flush=True)
    return best,stats

def seed(logq,model,min_d=1):
    q=1<<logq
    best=None
    for size,params,sign,ver,m in [p.RECORDS[logq,'full'],p.SINGLE_TREE[logq]]:
        h,d,k,a,w,l,S=params
        if d<min_d: continue
        row=witness(q,h,d,k,a,l,w,(w-1)*l-S,model)
        if best is None or row[0]<best[0]: best=row
    for h,d,k,a in ([(15,1,10,15),(14,1,9,17),(24,2,9,13),(22,2,8,16),(24,2,8,15),(26,2,9,13),(28,2,9,13)]
            if logq==16 else [(28,2,9,13),(14,1,13,16),(24,2,8,16),(24,2,9,14),(26,2,8,15)]):
        if d<min_d: continue
        if p.insecure(q,h,k,a) or not secure(q,h,k,a): continue
        start=(k-1)*a-22
        if start<min(p.octopus(k<<a,k)): continue
        for w in range(2,26):
            l=1
            while w**l<1<<128:l+=1
            for delta in range(3):
                ll=l+delta
                Dcap=dcaps(best[0]-1,h,d,k,a,ll,start,model)
                if Dcap<0: continue
                tree=(d<<(h//d))*(ll*w+2)-d
                room=(p.W-tree-3*(k<<a)-1)//d
                if room<=0: continue
                lo,hi=-1,min(Dcap,(w-1)*ll//2)
                if not hi>=0 or w**ll>room*p.word_count(ll,w,hi):continue
                while hi-lo>1:
                    mid=(hi+lo)//2
                    if w**ll<=room*p.word_count(ll,w,mid): hi=mid
                    else: lo=mid
                for D in range(hi,Dcap+1):
                    row=witness(q,h,d,k,a,ll,w,D,model)
                    if row[2]<=p.W and row[3]<=p.V:
                        if row[0]<best[0]: best=row
                        break
    return best

# Columns: h,d,k,a,w,l,S. The smaller-q restricted optima genuinely differ.
CANDIDATES={
    (16,'headline',1):(14,1,9,17,5,56,160),
    (16,'headline',2):(24,2,9,13,6,50,182),
    (20,'headline',1):(26,2,9,14,6,50,180),
    (20,'headline',2):(26,2,9,14,6,50,180),
    (16,'sage',1):(15,1,10,15,4,64,129),
    (16,'sage',2):(28,2,10,11,4,64,136),
    (20,'sage',1):(28,2,9,13,4,64,134),
    (20,'sage',2):(28,2,9,13,4,64,134),
}

def certify(logq,model,min_d):
    h,d,k,a,w,l,S=CANDIDATES[logq,'headline' if model=='headline-full' else model,min_d]
    q=1<<logq
    assert d>=min_d and h%d==0 and w**(l-1)<(1<<128)<=w**l
    assert secure(q,h,k,a)
    row=witness(q,h,d,k,a,l,w,(w-1)*l-S,model)
    gas,size,sign,verify,m,_=row
    assert sign<=p.W and verify<=p.V
    best,counts=improvements(logq,model,row,min_d)
    assert best==row
    extra=m+5*((k-1).bit_length()+a)+26 if model=='sage' else 0
    ops=verify+extra
    execution=SHORT[ops] if model=='headline' else EG[ops]
    return dict(log2_queries=logq,min_layers=min_d,objective=model,
        h=h,d=d,k=k,a=a,w=w,l=l,S=S,m=m,bytes=size,sign_hashes=sign,
        verify_hashes=verify,operations=ops,execution_gas=execution,
        calldata_floor=40*size,standard_plus_execution=16*size+execution,minimum=gas,
        strict_exclusion_counts=dict(sorted(counts.items())))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('logq',type=int,nargs='?',choices=(16,20))
    parser.add_argument('model',nargs='?',choices=['sage','headline','headline-full'])
    parser.add_argument('--all',action='store_true')
    parser.add_argument('--min-d',type=int,choices=(1,2),default=1)
    parser.add_argument('--verbose',action='store_true')
    parser.add_argument('--output',type=Path,help='write the deterministic complete result as JSON')
    opts=parser.parse_args()
    if (opts.logq is None)!=(opts.model is None):
        parser.error('supply both logq and model, or neither to verify the full suite')
    if opts.logq is None:
        rows=[certify(q,m,d) for q in (16,20)
              for m in ('headline','headline-full','sage') for d in (1,2)]
        out=json.dumps(dict(audit_sha256=audit_hash,rows=rows),indent=2)+'\n'
        if opts.output:
            opts.output.write_bytes(out.encode())
        else:
            print(out,end='')
    else:
        win=seed(opts.logq,opts.model,opts.min_d)
        print(opts.logq,opts.model,'seed',win,flush=True)
        if opts.all:
            print('final',opts.logq,opts.model,improvements(opts.logq,opts.model,win,opts.min_d,opts.verbose),flush=True)
