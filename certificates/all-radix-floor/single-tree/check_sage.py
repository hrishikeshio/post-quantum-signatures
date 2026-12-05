"""Run via sage -python after sage --preparse costs.sage in the study checkout."""
import json
from pathlib import Path
import runpy
import sys
from sage.all import ZZ

sys.path.insert(0,str(Path.cwd()))
model=runpy.run_path('costs.sage.py',run_name='single_tree_study')
for q,k,a,w,l,s,m,expected in [
    (65536,9,17,8,43,206,118,(2980,239,178569,9997696)),
    (1048576,13,16,12,36,281,170,(3764,315,215000,9967629)),
]:
    for f in ('compute_size','compute_signing_time','compute_verification_time','estimate_contract_verify_gas'):
        model[f].__globals__['compute_wots_l']=lambda scheme,radix: ZZ(l)
    scheme='W+C_P+FP'
    args=tuple(map(ZZ,(14,1,a,k,w,s)))+(scheme,)
    signing=model['compute_signing_time'](*args,include_worst=False)
    assert signing['mmax']==m
    b=int(model['compute_size'](*args[:5],scheme,ZZ(m)))
    h=int(model['compute_verification_time'](*args,ZZ(m))['hashes'])
    execution=int(model['estimate_contract_verify_gas'](*args,ZZ(m)))
    g=int(model['compute_total_verify_gas'](ZZ(b),ZZ(execution),zero_bytes=0,calldata_model='7623')['total_verify_gas'])
    sign=int(signing['hashes'])
    assert (b,h,g,sign)==expected
    ops=h+m+5*((k*(1<<a)-1).bit_length())+26
    print(json.dumps(dict(bytes=b,verifier_hashes=h,calibrated_gas=g,signer_hashes=sign,
                          signing_queries=q,operations=ops,execution_gas=execution,cutoff=m)))
