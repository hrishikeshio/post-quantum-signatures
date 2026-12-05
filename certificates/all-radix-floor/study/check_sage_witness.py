"""Run in the preparsed, pinned SPHINCs parameter study under Sage 10.6."""
import runpy
import sys
from pathlib import Path

from sage.all import ZZ

sys.path.insert(0, str(Path.cwd()))
model = runpy.run_path("costs.sage.py", run_name="cost_model")
signing = model["compute_signing_time"]
verification = model["compute_verification_time"]
byte_count = model["compute_size"]
original_length = signing.__globals__["compute_wots_l"]
scheme = "W+C_P+FP"
profiles = [
    ("floor", 24, 2, 9, 13, 24, 27, 466, (2760, 431, 9675993, 83)),
    ("floor", 24, 2, 8, 16, 24, 27, 463, (2936, 448, 9981219, 95)),
    ("ceiling", 24, 2, 9, 13, 24, 28, 480, (2792, 449, 9698479, 83)),
    ("ceiling", 24, 2, 8, 16, 22, 29, 450, (3000, 450, 9903881, 95)),
    ("ceiling", 14, 1, 9, 17, 8, 43, 206, (2980, 239, 9997696, 118)),
    ("ceiling", 14, 1, 13, 16, 12, 36, 281, (3764, 315, 9967629, 170)),
]
for mode, h, d, k, a, w, length, target, expected in profiles:
    try:
        print("Original length at radix", w, original_length(scheme, ZZ(w)))
    except TypeError as error:
        print("Original length at radix", w, "raises", type(error).__name__)
    if mode == "floor":
        assert w**length <= 2**128 < w**(length + 1)
    else:
        assert w**(length - 1) < 2**128 <= w**length
    for routine in (signing, verification, byte_count):
        routine.__globals__["compute_wots_l"] = lambda scheme, radix: ZZ(length)
    arguments = tuple(map(ZZ, (h, d, a, k, w, target))) + (scheme,)
    work = signing(*arguments, include_worst=False)
    cutoff = work["mmax"]
    verify = verification(*arguments, cutoff)["hashes"]
    size = byte_count(*map(ZZ, (h, d, a, k, w)), scheme, cutoff)
    actual = (size, verify, work["hashes"], cutoff)
    print(mode, k, a, w, length, target, actual, flush=True)
    assert actual == expected
