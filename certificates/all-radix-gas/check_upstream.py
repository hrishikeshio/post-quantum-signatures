"""Run with Sage in the pinned study checkout after sage --preparse costs.sage.

An optional JSON list of profiles has rows
[name, family, logq, h, d, a, k, w, length, target, z].
The upstream implementation uses z=a. Other values extend the number of
forced zero bits in the FORS+C signer and change its expected work explicitly.
"""
from pathlib import Path
import json
import runpy
import sys
from sage.all import ZZ
from gas_model import measure, source_compute


def main():
    model = runpy.run_path("costs.sage.py", run_name="study")
    signing = model["compute_signing_time"]
    verify = model["compute_verification_time"]
    price = model["estimate_contract_verify_gas"]
    size = model["compute_size"]
    fractional = price.__globals__
    # The signer cap implies PORS population < 2^22. Its cutoff is at most
    # the raw hash count, so every feasible PORS operations count is <= 1036.
    for ops in range(1037):
        native = fractional["round"](fractional["ASM_MODEL_INTERCEPT"] + fractional["ASM_MODEL_PER_OP"] * ZZ(ops))
        assert native == source_compute(ops)
    rows = [
        ["PR134-A", "pors", 16, 24, 2, 13, 9, 16, 32, 356, None],
        ["PR134-B", "pors", 20, 24, 2, 16, 8, 16, 32, 354, None],
        ["PR134-C", "pors", 16, 15, 1, 15, 10, 4, 64, 129, None],
        ["PR134-D", "pors", 20, 28, 2, 13, 9, 4, 64, 134, None],
        ["PR137-bytes-16", "pors", 16, 24, 2, 13, 9, 24, 28, 480, None],
        ["PR137-bytes-20", "pors", 20, 24, 2, 16, 8, 22, 29, 450, None],
        ["PR135-gas-16", "fors", 16, 14, 1, 17, 9, 6, 50, 174, 17],
    ]
    if len(sys.argv) == 2:
        rows.extend(json.loads(Path(sys.argv[1]).read_text()))
    for name, family, logq, h, d, a, k, w, length, target, z in rows:
        assert w**length >= 2**128
        scheme = {"pors":"W+C_P+FP","fors":"W+C_F+C"}[family]
        for routine in (price, size, signing, verify):
            routine.__globals__["compute_wots_l"] = lambda scheme, radix: ZZ(length)
        args = tuple(map(ZZ, (h, d, a, k, w, target))) + (scheme,)
        sign = signing(*args, include_worst=False)
        cutoff = int(sign["mmax"])
        actual_bytes = int(size(*args[:5], scheme, cutoff))
        actual_hashes = int(verify(*args, cutoff)["hashes"])
        actual_compute = price(*args, cutoff)
        actual_total = int(model["compute_total_verify_gas"](actual_bytes, actual_compute, calldata_model="7623")["total_verify_gas"])
        expected = measure(family, h, d, a, k, w, length, target, cutoff)
        assert (actual_bytes, actual_hashes, actual_total) == (expected[0], expected[1], expected[4])
        sign_hashes = int(sign["hashes"])
        if family == "fors":
            assert z >= a
            sign_hashes += 2 * (2**z - 2**a)
        print(json.dumps(dict(name=name, family=family, cutoff=cutoff, ops=expected[2],
                  headline=expected[3], upstream=[actual_bytes, actual_hashes, actual_total, sign_hashes, 2**logq])),flush=True)


if __name__ == "__main__":
    main()
