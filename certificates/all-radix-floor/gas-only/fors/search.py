"""Exhaust full-word FORS+C bytes under the signer and source-calibrated gas caps."""

import argparse
from collections import Counter
from functools import cache
import json
from math import comb
from pathlib import Path


HERE = Path(__file__).resolve().parent
from model import CAP, CAPACITY, UNIT, ceildiv, choose_count, minimum_radix
from model import precise_required_z, unground_security_lower, gas, max_hashes


GAS_CEILING = 189168
UPPER_BYTES = {16: 3364, 20: 3848}


@cache
def compositions(deficit, length):
    return comb(deficit + length - 1, length - 1)


@cache
def raw_hash_limit(size, raw_cap=None):
    # The pinned estimator charges one more operation than the raw count.
    allowance = max_hashes(GAS_CEILING, size) - 1
    return allowance if raw_cap is None else min(allowance, raw_cap)


def search(p, ceiling, layer_scope, collect=False, raw_cap=None):
    q = 1 << p
    ceiling = min(ceiling, GAS_CEILING // 40)
    modes = {"fixed": None, "extended": None}
    counts = Counter()
    rows = []
    terminals = []
    # Even the impossible case where the entire verifier allowance goes to one
    # word cannot make a length discarded here fit the signer budget.
    lengths = [(l, minimum_radix(l, False)) for l in range(1, ceiling // 16 + 1)
               if CAP * compositions(raw_hash_limit(0, raw_cap), l) >= CAPACITY]
    assert lengths
    min_length = lengths[0][0]
    min_width = min(l * w for l, w in lengths)
    max_layers = (ceiling - 32) // (4 + 16 * (1 + min_length))
    layers = {"all": range(1, max_layers + 1), "one": (1,),
              "multiple": range(2, max_layers + 1)}[layer_scope]
    for d in layers:
        for u in range(1, CAP.bit_length()):
            h = d * u
            room = (ceiling - 32 - 4 * d) // 16 - h
            if room < d * min_length + 2:
                break
            top = 1 << u
            min_tree = d * (top * (min_width + 2) - 1)
            for k in range(2, (room - d * min_length) // 2 + 2):
                for a in range(1, CAP.bit_length()):
                    nodes = (k - 1) * (a + 1)
                    max_length = (room - nodes) // d
                    if max_length < min_length:
                        break
                    fors = (k - 1) * (3 * (1 << a) - 1) + 1
                    free = CAP - min_tree - fors - d
                    if free < 2 << a:
                        break
                    base_bytes = 32 + 4 * d + 16 * (h + nodes)
                    base_hashes = 2 + h + nodes + 2 * d
                    min_bytes = base_bytes + 16 * d * min_length
                    deficit_bound = (raw_hash_limit(min_bytes, raw_cap) - base_hashes) // d
                    if deficit_bound < 0:
                        break
                    best_trials = (CAP - min_tree - fors - (2 << a)) // d
                    if best_trials * compositions(deficit_bound, max_length) < CAPACITY:
                        continue
                    counts["relaxed_shapes"] += 1
                    max_z = (free // 2).bit_length() - 1
                    # A directed lower bound can only rule out insecure shapes.
                    if unground_security_lower(q, h, k, a) * CAPACITY > UNIT << max_z:
                        continue
                    z = precise_required_z(q, h, k, a)
                    if z > max_z:
                        continue
                    counts["secure_shapes"] += 1
                    forest = fors + (2 << z)
                    for l, start_radix in lengths:
                        if l > max_length:
                            break
                        size = base_bytes + 16 * d * l
                        max_deficit = (raw_hash_limit(size, raw_cap) - base_hashes) // d
                        if max_deficit < 0:
                            break
                        max_words = compositions(max_deficit, l)
                        # A fixed-sum layer has at most w^(l-1) words, by deleting
                        # one digit. Thus the rounded WOTS trials are at least w.
                        max_radix = ((CAP - forest) // d - 2 * top + 1) // (top * l + 1)
                        for w in range(start_radix, max_radix + 1):
                            tree = d * (top * (l * w + 2) - 1)
                            trials = (CAP - forest - tree) // d
                            volume = w ** l
                            if trials * max_words < volume:
                                break  # trial budget falls as w rises, while volume grows
                            counts["radix_terminals"] += 1
                            terminal = dict(h=h, d=d, k=k, a=a, z=z, l=l, w=w, size=size,
                                            max_deficit=max_deficit, max_wots_trials=trials)
                            if collect:
                                terminals.append(terminal)
                            required_words = ceildiv(volume, trials)
                            # The unrestricted composition bound is nondecreasing;
                            # the exact layer count is evaluated for every remaining e.
                            for deficit in range(min(max_deficit, l * (w - 1)) + 1):
                                if compositions(deficit, l) < required_words:
                                    continue
                                counts["exact_digit_counts"] += 1
                                word_count = choose_count(w, l, deficit)
                                if word_count < required_words:
                                    continue
                                hashes = base_hashes + d * deficit
                                signer = tree + forest + d * ceildiv(volume, word_count)
                                measured_gas = gas(size, hashes + 1)
                                assert signer <= CAP and measured_gas <= GAS_CEILING
                                assert raw_cap is None or hashes <= raw_cap
                                row = terminal | dict(s=l * (w - 1) - deficit, deficit=deficit,
                                    word_count=word_count, wots_trials=ceildiv(volume, word_count),
                                    signer=signer, verifier=hashes, gas=measured_gas, operations=hashes + 1)
                                rows.append(row)
                                for mode in ("extended", "fixed") if z == a else ("extended",):
                                    if modes[mode] is None or (size, measured_gas, signer) < (
                                            modes[mode]["size"], modes[mode]["gas"], modes[mode]["signer"]):
                                        modes[mode] = row
                                break  # every later deficit gives at least this gas, with identical bytes
    return dict(p=p, queries=q, gas_ceiling=GAS_CEILING, hash_ceiling=raw_cap,
                signer_ceiling=CAP, threshold=ceiling, layer_scope=layer_scope, minima=modes,
                diagnostics=dict(counts), passing_rows=len(rows), terminals=terminals)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, choices=(16, 20))
    parser.add_argument("--ceiling", type=int)
    parser.add_argument("--layers", choices=("all", "one", "multiple"), default="all")
    parser.add_argument("--raw-cap", type=int, choices=(450,), help="rerun the dual-verifier-cap comparison")
    parser.add_argument("--terminals", action="store_true")
    args = parser.parse_args()
    # An all-layer incumbent is available at each budget. For restricted scope
    # the default calldata ceiling closes the entire search even if no row exists.
    ceiling = args.ceiling or (UPPER_BYTES[args.p] if args.layers == "all" else GAS_CEILING // 40)
    report = search(args.p, ceiling, args.layers, args.terminals, args.raw_cap)
    if args.ceiling is None and args.layers == "all":
        assert all(report["minima"].values()), "Need a feasible incumbent"
    label = f"q{args.p}-{args.layers}"
    if args.raw_cap is not None:
        label += f"-raw-cap-{args.raw_cap}"
    if args.ceiling:
        label += f"-{args.ceiling}"
    data = json.dumps(report, indent=2) + "\n"
    (HERE / f"{label}.json").write_text(data, encoding="utf8", newline="\n")
    print(data, end="")


if __name__ == "__main__":
    main()
