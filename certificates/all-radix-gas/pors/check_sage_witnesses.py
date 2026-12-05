"""Run with Sage's Python after preparsing the pinned upstream costs.sage."""
from pathlib import Path
import json
import runpy
import sys
from sage.all import ZZ

rows=json.loads(Path(sys.argv[1]).read_bytes())['rows']
sys.path.insert(0,str(Path.cwd()))
study=runpy.run_path('costs.sage.py',run_name='pors_cost_study')
scheme='W+C_P+FP'
seen=set()
for row in rows:
    h,d,k,a,w,l,S=(int(row[key]) for key in ('h','d','k','a','w','l','S'))
    identity=(h,d,k,a,w,l,S)
    if identity in seen: continue
    seen.add(identity)
    assert w**(l-1)<2**128<=w**l
    for key in ('compute_size','compute_verification_time','compute_signing_time',
                'estimate_contract_verify_gas'):
        study[key].__globals__['compute_wots_l']=lambda scheme,radix: ZZ(l)
    args=tuple(map(ZZ,(h,d,a,k,w,S)))+(scheme,)
    signer=study['compute_signing_time'](*args,include_worst=False)
    m=signer['mmax']
    verify=study['compute_verification_time'](*args,m)['hashes']
    size=study['compute_size'](*map(ZZ,(h,d,a,k,w)),scheme,m)
    execution=study['estimate_contract_verify_gas'](*args,m)
    calibrated=study['compute_total_verify_gas'](size,execution,zero_bytes=0,
        calldata_model='7623')['total_verify_gas']
    assert (size,signer['hashes'],verify,m)==tuple(row[key] for key in (
        'bytes','sign_hashes','verify_hashes','m'))
    ops=int(verify+m+5*((k-1).bit_length()+a)+26)
    assert calibrated==max(40*size,16*size+round(36117.58115183245+194.2041884816754*ops))
    print(identity,int(m),int(size),int(verify),int(signer['hashes']),int(calibrated),flush=True)
