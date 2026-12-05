"""Check single-tree signer-only profiles against pinned SageMath 10.6 study routines."""
from hashlib import sha1
import json
from pathlib import Path
import runpy
import sys

from sage.all import ZZ

for name, identity in {
    "costs.sage": "e88acdf05004450439cd8531ba3a1667bbcd49ce",
    "security.sage": "67b2903342a9bb2129f79807f636bca1b087c773",
    "octopus_pmf.py": "23e4d461337dd21cb45c2a98944c27ee8d4e381a"
}.items():
    raw = Path(name).read_bytes()
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == identity
sys.path.insert(0, str(Path.cwd()))
model = runpy.run_path("costs.sage.py", run_name="one_tree_signer_study")
certificate = Path(__file__).resolve().parent
profiles = list(map(Path, sys.argv[1:])) or [certificate / f"pors{power}.json" for power in (16, 20)]
for path in profiles:
    report = json.loads(path.read_bytes())
    h,d,k,a,w,length,target = map(ZZ,report["params"])
    assert d == 1 and w**(length-1)<2**128<=w**length
    model["compute_size"].__globals__["compute_wots_l"] = lambda _scheme,_w: length
    scheme = "W+C_P+FP"
    params = (h,d,a,k,w,target,scheme)
    signer = model["compute_signing_time"](*params,include_worst=False)
    m = ZZ(signer["mmax"])
    b = int(model["compute_size"](*params[:5],scheme,m))
    v = int(model["compute_verification_time"](*params,m)["hashes"])
    execution = model["estimate_contract_verify_gas"](*params,m)
    g = int(model["compute_total_verify_gas"](ZZ(b),execution,zero_bytes=0,calldata_model="7623")["total_verify_gas"])
    assert (b,int(m),int(signer["hashes"]),v,g) == tuple(report[key] for key in
            ("minimum","cutoff","sign","raw","source_gas"))
    print(json.dumps(dict(queries=1<<report["log_queries"], bytes=b, cutoff=int(m),
                          signing=int(signer["hashes"]), verifier=v, gas=g)))
