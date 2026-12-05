"""Replay four integer floor-length profiles in the pinned SPHINCS− cost routines."""
from pathlib import Path
import json
import runpy
import sys
from sage.all import ZZ

sys.path.insert(0, str(Path.cwd()))
study = runpy.run_path("costs.sage.py", run_name="floor_length_study")
scheme = "W+C_P+FP"
profiles = [
    (16,24,2,9,13,24,27,466,83,2760,9675993,431),
    (20,24,2,8,16,24,27,463,95,2936,9981219,448),
    (16,14,1,10,16,13,34,281,124,2948,9765487,278),
    (20,14,1,13,16,13,34,285,170,3732,9990057,323),
]
for p,h,d,k,a,w,l,s,m,size,work,verification in profiles:
    assert w**l <= 2**128 < w**(l+1)
    study["compute_size"].__globals__["compute_wots_l"] = lambda _scheme,_radix: ZZ(l)
    args = tuple(map(ZZ,(h,d,a,k,w,s))) + (scheme,)
    signing = study["compute_signing_time"](*args,include_worst=False)
    assert (int(signing["mmax"]),int(signing["hashes"])) == (m,work)
    assert study["compute_size"](*args[:5],scheme,ZZ(m)) == size
    assert study["compute_verification_time"](*args,ZZ(m))["hashes"] == verification
    execution = int(study["estimate_contract_verify_gas"](*args,ZZ(m)))
    gas = int(study["compute_total_verify_gas"](ZZ(size),ZZ(execution),zero_bytes=0,calldata_model="7623")["total_verify_gas"])
    print(json.dumps(dict(signing_queries=2**p,layers=d,bytes=size,signer_hashes=work,
                          verifier_hashes=verification,cutoff=m,execution_gas=execution,calibrated_gas=gas)))
