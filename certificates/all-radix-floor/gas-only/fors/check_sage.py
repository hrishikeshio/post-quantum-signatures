"""Validate search winners with the byte-identical pinned Sage functions."""

import hashlib
import json
from pathlib import Path
import runpy
import sys

from sage.all import ZZ


BLOBS = {"costs.sage": "e88acdf05004450439cd8531ba3a1667bbcd49ce",
         "security.sage": "67b2903342a9bb2129f79807f636bca1b087c773",
         "octopus_pmf.py": "23e4d461337dd21cb45c2a98944c27ee8d4e381a"}
for name, expected in BLOBS.items():
    data = Path(name).read_bytes()
    blob = b"blob " + str(len(data)).encode() + b"\0" + data
    assert hashlib.sha1(blob).hexdigest() == expected, f"Pinned Git blob changed: {name}"

sys.path.insert(0, str(Path.cwd()))
model = runpy.run_path("costs.sage.py", run_name="gas_capped_fors_study")
scheme = "W+C_F+C"
for path in map(Path, sys.argv[1:]):
    report = json.loads(path.read_bytes())
    for mode, row in report["minima"].items():
        if row is None:
            continue
        h, d, a, k, w, s = (ZZ(row[key]) for key in ("h", "d", "a", "k", "w", "s"))
        l, z = ZZ(row["l"]), ZZ(row["z"])
        for fn in ("compute_size", "compute_signing_time", "compute_verification_time", "estimate_contract_verify_gas"):
            model[fn].__globals__["compute_wots_l"] = lambda scheme, radix: l
        nwords = int(model["compute_nu"](l, s, w))
        size = int(model["compute_size"](h, d, a, k, w, scheme))
        raw = int(model["compute_verification_time"](h, d, a, k, w, s, scheme)["hashes"])
        execution = int(model["estimate_contract_verify_gas"](h, d, a, k, w, s, scheme))
        gas = int(model["compute_total_verify_gas"](ZZ(size), ZZ(execution), zero_bytes=0,
                  calldata_model="7623")["total_verify_gas"])
        pinned_signing = int(model["compute_signing_time"](h, d, a, k, w, s, scheme,
                             include_worst=False)["hashes"])
        # The source signer fixes z=a. The extension charges two hashes per
        # additional expected forced-zero grinding trial.
        extension = int(2 * (2 ** z - 2 ** a))
        signer = pinned_signing + extension
        assert (size, raw, gas, signer, nwords) == tuple(row[key] for key in
            ("size", "verifier", "gas", "signer", "word_count"))
        print(json.dumps(dict(p=report["p"], mode=mode, layer_scope=report["layer_scope"],
                              bytes=size, verifier=raw, gas=gas, execution=execution,
                              signer=signer, pinned_signer=pinned_signing,
                              extension_signer_delta=extension, word_count=nwords)))
