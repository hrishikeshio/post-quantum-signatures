"""Replay the gas-constrained PORS witnesses using the pinned study routines."""
from hashlib import sha1
import json
from pathlib import Path
import runpy
import sys

from sage.all import ZZ


def check_study_files():
    for name, identifier in {
        "costs.sage": "e88acdf05004450439cd8531ba3a1667bbcd49ce",
        "security.sage": "67b2903342a9bb2129f79807f636bca1b087c773",
        "octopus_pmf.py": "23e4d461337dd21cb45c2a98944c27ee8d4e381a",
    }.items():
        raw = Path(name).read_bytes()
        assert sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == identifier


def verify(model, report):
    profile = report["witness"]
    h, d, a, k, w, target = (ZZ(profile[key]) for key in ("h", "d", "a", "k", "w", "target"))
    length = ZZ(profile["l"])
    assert w ** (length - 1) < 2**128 <= w**length
    # Supply the article's full-word length to each of the pinned functions.
    model["compute_size"].__globals__["compute_wots_l"] = lambda scheme, radix: length
    scheme = "W+C_P+FP"
    flags = (h, d, a, k, w, target, scheme)
    signing = model["compute_signing_time"](*flags, include_worst=False)
    cutoff = ZZ(signing["mmax"])
    size = int(model["compute_size"](*flags[:5], scheme, cutoff))
    hashes = int(model["compute_verification_time"](*flags, cutoff)["hashes"])
    execution = int(model["estimate_contract_verify_gas"](*flags, cutoff))
    cost = int(model["compute_total_verify_gas"](ZZ(size), ZZ(execution), zero_bytes=0,
               calldata_model="7623")["total_verify_gas"])
    assert (int(signing["hashes"]), int(cutoff), size, hashes, cost) == tuple(
        profile[key] for key in ("signing_hashes", "m", "bytes", "verifier_hashes", "gas"))
    assert int(signing["hashes"]) <= 10_000_000 and hashes <= 450 and cost <= 189_168
    return dict(queries=1 << report["logq"], layers=int(d), bytes=size, signing=int(signing["hashes"]),
                hashes=hashes, cutoff=int(cutoff), execution=execution, gas=cost)


if __name__ == "__main__":
    check_study_files()
    sys.path.insert(0, str(Path.cwd()))
    model = runpy.run_path("costs.sage.py", run_name="gas_budget_study")
    for path in map(Path, sys.argv[1:]):
        print(json.dumps(verify(model, json.loads(path.read_bytes()))))
