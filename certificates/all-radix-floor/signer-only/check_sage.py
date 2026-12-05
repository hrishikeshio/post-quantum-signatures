"""Run via sage -python after sage --preparse costs.sage in the study checkout."""
import json
from pathlib import Path
import runpy
import sys
from sage.all import ZZ

sys.path.insert(0,str(Path.cwd()))
model=runpy.run_path('costs.sage.py',run_name='signer_only_study')
for q,height,d,k,a,w,l,s,m,expected in [
    (65536,18,2,9,15,566,14,5809,101,(2536,4335,961682,9846229)),
    (1048576,27,3,10,12,371,15,4161,86,(2732,4297,951612,9990836)),
]:
    for f in ('compute_size','compute_signing_time','compute_verification_time','estimate_contract_verify_gas'):
        model[f].__globals__['compute_wots_l']=lambda scheme,radix: ZZ(l)
    scheme='W+C_P+FP'
    args=tuple(map(ZZ,(height,d,a,k,w,s)))+(scheme,)
    signing=model['compute_signing_time'](*args,include_worst=False)
    assert signing['mmax']==m
    b=int(model['compute_size'](*args[:5],scheme,ZZ(m)))
    h=int(model['compute_verification_time'](*args,ZZ(m))['hashes'])
    execution=int(model['estimate_contract_verify_gas'](*args,ZZ(m)))
    g=int(model['compute_total_verify_gas'](ZZ(b),ZZ(execution),zero_bytes=0,calldata_model='7623')['total_verify_gas'])
    sign=int(signing['hashes'])
    assert (b,h,g,sign)==expected
    print(json.dumps(dict(bytes=b,verifier_hashes=h,calibrated_gas=g,signer_hashes=sign,
                          signing_queries=q,layers=d,execution_gas=execution,cutoff=m)))
