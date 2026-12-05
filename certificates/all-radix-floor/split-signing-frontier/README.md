# Signing work and verifier gas at the minimum SPHINCS− signature size

**Hrishikesh Huilgolkar (@hrishikeshio)**

At 1,048,576 signing queries, a 2,984-byte signature can use **9,217,353 expected signing hashes and 212,036 modeled verifier gas**. At the same size, TrackZone1's first construction used 9,239,482 signing hashes and 213,007 gas. The new parameter choice saves **22,129 signing hashes and 971 verifier gas**. Two more parameter choices also improve both costs. [TrackZone1's construction](https://github.com/MuncleUscles/post-quantum-signatures/pull/154) · [Previous byte and gas minima](../split-gas-at-minimum-size/README.md)

At a fixed number of signing queries and signature bytes, a row belongs in the table when no feasible choice uses both equal or less signing work and equal or less verifier gas, with at least one strict improvement. All rows use two PORS+FP layers. The layer tuple lists height, radix, length and target digit sum, in that order.

| Queries | Bytes | Raw verifier hashes | Modeled gas | Expected signing hashes | Bottom layer | Top layer |
| ---: | ---: | ---: | ---: | ---: | --- | --- |
| 65,536 | 2,792 | 448 | 205,469 | 9,937,264 | (12, 24, 28, 481) | (12, 24, 28, 480) |
| 65,536 | 2,792 | 449 | 205,663 | 9,698,479 | (12, 24, 28, 480) | (12, 24, 28, 480) |
| 65,536 | 2,792 | 450 | 205,857 | 9,491,481 | (12, 24, 28, 480) | (12, 24, 28, 479) |
| 1,048,576 | 2,984 | 441 | 211,454 | 9,888,063 | (11, 24, 28, 481) | (12, 20, 30, 423) |
| 1,048,576 | 2,984 | 442 | 211,648 | 9,626,860 | (11, 24, 28, 481) | (12, 20, 30, 422) |
| 1,048,576 | 2,984 | 443 | 211,842 | 9,388,075 | (11, 24, 28, 480) | (12, 20, 30, 422) |
| 1,048,576 | 2,984 | 444 | 212,036 | 9,217,353 | (11, 24, 28, 481) | (12, 20, 30, 420) |
| 1,048,576 | 2,984 | 445 | 212,231 | 9,204,902 | (11, 20, 30, 419) | (12, 24, 28, 481) |
| 1,048,576 | 2,984 | 447 | 212,619 | 9,204,026 | (11, 27, 27, 523) | (12, 18, 31, 390) |

At the smaller query volume, spending 388 more modeled gas than the cheapest verifier saves 445,783 signing hashes. At the larger volume, spending 1,165 more modeled gas saves 684,037 signing hashes. All smaller-volume rows use PORS parameters `(k, a, m) = (9, 13, 83)`. All larger-volume rows use `(8, 16, 95)`.

## Evidence and scope

The byte-floor theorem applies across independent layer heights, full-capacity integer radices, word lengths and target sums, under the study's 10,000,000 expected signing-hash and 450 raw verifier-hash caps. It excludes FORS+C at both byte minima under either study occupancy predicate. A combined Lean theorem proves that the nine rows above give every efficient signing-work and verifier-gas pair. For every feasible profile at the corresponding byte minimum, at least one row uses the same or less signing work and the same or less verifier gas. [Complete frontier theorem and source archive](exact/README.md) · [Byte theorem](../split-universal/README.md) · [Gas theorem](../split-gas-at-minimum-size/README.md)

Both enumerations start from the same published list of remaining parameter ranges after the all-radix search bounds. The first repeats the original pair search in all 18 and 26 ranges, retains every passing row, and independently replays each displayed witness. The second requires exact byte equality from the start, finds the minimum radix by binary search, counts WOTS+C words by sliding polynomial sums, and tests every cutoff before the chosen one. It matches all 17 and 266 passing row counts and all nine pairs of costs. These counts use the search's layer-order convention. An exchange of equivalent layers can describe the same costs. [Search bounds and reproduction](../split-pors/README.md) · [Smaller-volume results](q16.json) · [Larger-volume results](q20.json)

`MixedFrontier.allNine` proves that each row satisfies the full mixed-layer feasibility model and attains its listed signature size, signing work, raw verifier hashes, source operations and calibrated gas. `MixedFrontier.strictlyBetter154` checks TrackZone1's original layers in the same model and compares them with all three choices that improve both costs. Both proofs use the actual fixed-sum word counts and first qualifying Octopus cutoff. `MixedFrontier.canonicalRetry95` verifies that the study's exact Octopus count gives 383,848 retries at cutoff 95 for the larger-volume geometry. [Attainment proof](Frontier.lean) · [Dependency audit](attainment-audit.json) · [Retry count](RetryBridge.lean)

Verifier gas uses the study's calibration with nonzero calldata bytes and excludes the base transaction charge. Signing work uses the study's expected, rounded retry counts. Hex-Capital analyzed the chance of exceeding a fixed signing deadline for two particular profiles. PRs #141 and #160 map other tradeoffs, varying signature size against raw verifier hashes or gas. [Hard signing deadlines](https://github.com/MuncleUscles/post-quantum-signatures/pull/171) · [Size and raw verifier hashes](https://github.com/MuncleUscles/post-quantum-signatures/pull/141) · [Size and headline gas](https://github.com/MuncleUscles/post-quantum-signatures/pull/160)

## Reproduction

Use Python 3.12 or newer. From this directory, run the following commands. To regenerate the input geometry ranges from the study inequalities, run the neighboring `split-pors/run.sh` first.

```sh
python3 -B sweep.py 16 ../split-pors /tmp/q16.json
python3 -B sweep.py 20 ../split-pors /tmp/q20.json
cmp q16.json /tmp/q16.json
cmp q20.json /tmp/q20.json
python3 -B crosscheck.py ../split-pors /tmp
```

To check the nine profiles, comparison with the original profile and the exact retry count, first rebuild the 54-module archive described in [the byte proof](../split-universal/README.md). Then run the command below using absolute paths. The script checks the pinned Lean and Mathlib revisions and compiles both source files at trust level zero.

```sh
bash check_witnesses.sh "$lean_root" "$mathlib" "$out/oleans" /tmp/frontier-check
```
