# Exact raw-hash signature minima under the stock FORS predicate

**Hrishikesh Huilgolkar (@hrishikeshio)**

`StockAllK.results` gives the smallest whole signature across FORS+C and PORS+FP with at most 10,000,000 expected signing hashes and 450 raw verification hashes. FORS+C uses `z=a` and the vanilla FORS risk from the pinned Sage dispatcher. The model covers all positive `k`, integer radices `w≥2`, lengths with `w^L≥2^128`, and attainable digit sums. There is no calibrated gas cap in these minima. Sage's built-in radix and length restrictions are outside this full-word model. [Pinned Sage dispatcher](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L837-L947)

| Scope and family | Signing queries | Minimum bytes | `(h,d,k,a,w,L,S,m)` | Expected signer hashes | Raw verifier hashes |
|---|---:|---:|---|---:|---:|
| Any layers, PORS+FP | 65,536 | 2,792 | `(24,2,9,13,24,28,480,83)` | 9,698,479 | 449 |
| Any layers, PORS+FP | 1,048,576 | 3,000 | `(24,2,8,16,22,29,450,95)` | 9,903,881 | 450 |
| Exactly one layer, PORS+FP | 65,536 | 2,980 | `(14,1,9,17,8,43,206,118)` | 9,997,696 | 239 |
| Exactly one layer, PORS+FP | 1,048,576 | 3,764 | `(14,1,13,16,12,36,281,170)` | 9,967,629 | 315 |
| Exactly one layer, FORS+C alone | 1,048,576 | 4,084 | `(14,1,13,16,13,35,285,–)` | 9,996,958 | 357 |

The first two witnesses have two layers, so the same global bounds and witnesses also give the minima over at least two layers. The PORS+FP predicate and cost model are unchanged. For `k≥2`, the stock FORS test implies the deployment test, and the previous universal lower bounds apply to every such FORS+C profile. @moltaphet proved a related generic security implication in PR 144. [Global deployed theorem](../global/Global.lean) · [One-tree deployed theorem](../single-tree/SingleMinima.lean) · [Related PR 144](https://github.com/MuncleUscles/post-quantum-signatures/pull/144)

The security comparison needs separate handling at `k=1`. The stock risk for any positive query count is at least `2^(-h-a)`, the match probability from the first query alone. The signer cap forces `a≤22`; security then gives `h≥106`. Lean checks the remaining bounded layer and word dimensions using the base signer cost alone and excludes every `k=1` profile of 4,084 bytes or fewer. This geometry check does not need the verifier cap. [Lean exclusion](StockKOne.lean) · [Independent integer check](check_k1.py)

For the FORS+C-only 4,084-byte minimum, every profile of at most that size and at most 450 verifier hashes already satisfies the 189,168 source gas cap. The prior gas-capped lower bound therefore excludes any cheaper profile in the raw-only set. Its attaining tuple meets the raw cap. The gas comparison serves only to transfer the earlier lower bound. [Stock single-tree witness and gas proof](../stock-fors-single/StockFors.lean)

## Standalone replay

The proof source imports the earlier Lean sources as untrusted proof dependencies. The baseline loads only Lean and Mathlib and checks that the earlier lower bounds are absent from the trusted baseline. Replay uses the Linux x86-64 Lean 4.36.0 release archive with SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`, cached Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, verifier source at `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`, Python 3.11 or newer, and `bubblewrap`. Place the archive beside the unpacked Lean directory or set `STOCK_ARCHIVE` to its path. Select a free CPU via `STOCK_CPU` if core 4 is unavailable. Set `STOCK_CERTIFICATES` if the sibling proof source directories are elsewhere.

```bash
out=/path/to/replay-output
lean_root=/path/to/lean-release
mathlib=/path/to/mathlib
verifier=/path/to/verifier

bash replay.sh export "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh audit "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh kernels "$out" "$lean_root" "$mathlib" "$verifier"
python3 compose.py "$out"
```

`replay.sh export` compiles all seven sources at trust zero. `kernels` runs the six release executables independently on the same export with one CPU and a 24 GiB virtual address-space cap. Nanoda and both CON kernels use one worker. The two CON kernels run in verified mode. The receipt records source and dependency hashes, serialized proof and baseline hashes, actual command lines and kernel exits. The portable archive retains the original checker report, every stream, and the baseline audit, and the composer verifies the member hashes. [Proof receipt](minima-evidence.json) · [Raw reports and logs](kernel-receipts.zip)

## Separate q16 gas-budget transfer

`StockGasTransfer.q16` keeps the 189,168 calibrated gas cap and optionally adds the 450 raw-hash cap. The two cap choices give the same joint minima for every positive `k`. At 65,536 queries the any-layer and one-layer minima are 2,980 bytes using the height-14 PORS+FP profile in the table. Requiring at least two layers gives 3,016 bytes at `(h,d,k,a,w,L,S,m)=(24,2,9,13,13,35,310,83)`, with 9,509,477 signing hashes, 341 verifier hashes and 188,273 calibrated gas. This separate result passed a trust-zero compile and sits outside the selected six-kernel export. After `replay.sh export`, run `bash replay.sh gas16 "$out" "$lean_root" "$mathlib" "$verifier"`. [Lean source](StockGasTransfer.lean) · [Compile receipt](gas16-evidence.json) · [Compiler output](gas16-compile.log)

## Source-calibrated gas for the attaining signatures

These are modeled charges for all-nonzero signature calldata, excluding the 21,000 transaction base. Gas is reported for each byte-minimizing witness.

| Signature family and layers | Bytes | Raw verifier hashes | EIP-7623 gas | Expected signer hashes | Signing queries |
|---|---:|---:|---:|---:|---:|
| PORS+FP, any | 2,792 | 449 | 205,663 | 9,698,479 | 65,536 |
| PORS+FP, any | 3,000 | 450 | 213,458 | 9,903,881 | 1,048,576 |
| PORS+FP, one | 2,980 | 239 | 178,569 | 9,997,696 | 65,536 |
| PORS+FP, one | 3,764 | 315 | 215,000 | 9,967,629 | 1,048,576 |
| FORS+C, one | 4,084 | 357 | 170,987 | 9,996,958 | 1,048,576 |

Sage replayed the witnesses at the pinned study revision. The byte theorem uses the two hash caps. [Any-layer PORS+FP gas](../../all-radix-gas/source-gas-check.jsonl) · [Single-layer PORS+FP gas](../single-tree/sage-results.jsonl) · [Stock FORS+C gas](../stock-fors-filter/sage-results.jsonl)

Allowing any extra FORS grinding `z≥a` under the same stock predicate preserves the feasible set of byte sizes. The extension was checked separately with pinned Lean at trust level zero. [Extra grinding proof](../stock-extra-grind/README.md)
