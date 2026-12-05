"""Replay exact FORS+C witnesses with the pinned SageMath 10.6 study code."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from sage.all import ZZ
from sage.env import SAGE_VERSION
from sage.repl.preparse import preparse_file

from search import HERE, verify_sources


OCTOPUS_PIN = "457ff071c3099042a952be648ed608f6da526829e58e50f9d2cf2588de1f1def"


def load_study(study):
    verify_sources(study)
    octopus = (study/"octopus_pmf.py").read_bytes().replace(b"\r\n",b"\n")
    if sha256(octopus).hexdigest() != OCTOPUS_PIN:
        raise ValueError("Pinned octopus_pmf.py mismatch")
    sys.path.insert(0,str(study))
    path = study/"costs.sage"
    namespace = {"__name__":"stock_fors_witness_replay","__file__":str(path)}
    # The Sage command-line preparser emits constants before the source imports.
    exec("from sage.all_cmdline import *",namespace)
    exec(compile(preparse_file(path.read_text(encoding="utf8")),str(path),"exec"),namespace)
    return namespace


def replay(model, record):
    row = record["winner"]
    h,d,a,k,w,s,l = (ZZ(row[key]) for key in ("h","d","a","k","w","target","l"))
    assert row["z"]==a and w**l>=2**128
    model["compute_wots_l"] = lambda _scheme,_radix: l
    scheme = "W+C_F+C"
    stock = model["scheme_security_type"](scheme)
    assert stock=="FORS"
    security = model["security_cached"](ZZ(record["signing_queries"]),h,k,a,stock)
    size = int(model["compute_size"](h,d,a,k,w,scheme))
    raw = int(model["compute_verification_time"](h,d,a,k,w,s,scheme)["hashes"])
    execution = model["estimate_contract_verify_gas"](h,d,a,k,w,s,scheme)
    gas = int(model["compute_total_verify_gas"](ZZ(size),execution,zero_bytes=0,
                                              calldata_model="7623")["total_verify_gas"])
    signer = int(model["compute_signing_time"](h,d,a,k,w,s,scheme,include_worst=False)["hashes"])
    words = int(model["compute_nu"](l,s,w))
    assert security>=128
    assert (size,raw,gas,signer,words)==tuple(row[key] for key in ("bytes","raw","gas","signer","word_count"))
    print(json.dumps(dict(sage=SAGE_VERSION, queries=record["signing_queries"], mode=record["mode"],
                          scope=record["layers"], bytes=size, raw=raw, gas=gas, signer=signer,
                          security=security)),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study-dir",type=Path,required=True)
    parser.add_argument("--results",type=Path,default=HERE/"results.json")
    parser.add_argument("--minimum-gas",type=Path,help="also check the minimum-gas witnesses")
    args=parser.parse_args()
    if SAGE_VERSION != "10.6":
        parser.error(f"This replay is pinned to SageMath 10.6, found {SAGE_VERSION}")
    model=load_study(args.study_dir.resolve())
    for row in json.loads(args.results.read_bytes())["results"]:
        if row["winner"] is not None:
            replay(model,row)
    if args.minimum_gas:
        for row in json.loads(args.minimum_gas.read_bytes()):
            assert row["minimum_gas"] == row["winner"]["gas"]
            replay(model, {"signing_queries": row["queries"], "mode": "minimum-gas",
                           "layers": row["layers"], "winner": row["winner"]})


if __name__=="__main__":
    main()
