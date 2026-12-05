# Smallest SPHINCS− signatures under a 189,168-gas budget

**Hrishikesh Huilgolkar (@hrishikeshio)**

At 65,536 signing queries, a **2,980-byte PORS+FP** signature fits in **178,569 modeled gas**. At 1,048,576 signing queries, the smallest signature is **3,256 bytes** and uses **174,052 modeled gas** with FORS+C grinding parameter `z≥a`. Fixing `z=a` as in the pinned signer gives **3,272 bytes** and **169,453 gas** at the higher query count. Every row also meets the 10,000,000 expected signing-hash and 450 verifier-hash caps.

| Signing queries | Allowed layers | FORS+C grinding allowed | Smallest bytes | Family | Layers used | Verifier hashes | Modeled gas |
|---:|---|---|---:|---|---:|---:|---:|
| 65,536 | Any or exactly one | Either rule | 2,980 | PORS+FP | 1 | 239 | 178,569 |
| 65,536 | At least two | Either rule | 3,016 | PORS+FP | 2 | 341 | 188,273 |
| 1,048,576 | Any or at least two | `z=a` | 3,272 | FORS+C | 2 | 416 | 169,453 |
| 1,048,576 | Any or at least two | `z≥a` | 3,256 | FORS+C | 2 | 441 | 174,052 |
| 1,048,576 | Exactly one | `z=a` | 4,084 | FORS+C | 1 | 357 | 170,987 |
| 1,048,576 | Exactly one | `z≥a` | 3,908 | FORS+C | 1 | 378 | 172,249 |

With only the two hash caps and any number of layers, the smallest signatures were 2,792 and 3,000 bytes. Their modeled gas was 205,663 and 213,458, respectively. Adding the gas budget costs 188 bytes at the smaller query count and 256 bytes at the larger one with extended FORS+C grinding. [Earlier byte proof](../global/README.md)

## PORS+FP at the larger signing budget

The smallest gas-feasible PORS+FP signature at 1,048,576 queries has **3,544 bytes**, two layers, 284 verifier hashes, and a cost of **188,370 gas**. With exactly one layer there is **no feasible PORS+FP signature of any size**. The calldata floor requires at most 4,729 bytes. Below that ceiling, the one-layer cost and security constraints rule out every profile, even after relaxing the Octopus grinding requirements. FORS+C still supplies one-layer solutions at this query count.

## Model and reproducibility

The proof covers integer radices `w≥2`, every positive word length with `w^l≥2^128`, every attainable digit sum, and all layer counts dividing the height. It uses the study’s classical clipped PORS+FP predicate and the effective FORS+C occupancy predicate for `k≥2`. The pinned FORS+C signer uses `z=a`. The extension charges two signer hashes per additional expected forced-zero grinding trial. PORS+FP uses exact rational Octopus cutoff probabilities. The source evaluates these probabilities in floating-point log form. All three winning PORS+FP cutoffs agree with Sage. The security conclusion is specific to the study's predicates and uniform-radix-word cost model. [Study and pinned source](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6)

Gas uses the study’s operations-based regression, all-nonzero calldata, and excludes the transaction’s 21,000 base gas. FORS+C charges one operation beyond the raw hash count. PORS+FP adds the Octopus cutoff, five times the height of its few-time tree, and 26 to the raw hash count. Execution estimates and total gas for each witness were independently reproduced with SageMath 10.6. [PORS+FP Sage results](pors-sage-results.jsonl) · [FORS+C Sage results](fors/sage-results.jsonl)

`CappedBytes.results` combines the joint minima, the family-specific bounds and a calibration check. For byte sizes divisible by four and greater than 2,016, the printed and full-precision regression coefficients give the same acceptance decision at this gas limit when applied to the same operation count. The gas amounts can differ by one. `PorsGasBytes.single20` gives the one-tree impossibility. [Lean source](CappedMinima.lean)

The standalone Linux checks use the Lean 4.36.0 release kernels on the same serialized proof. The receipt records each command, exit code, binary and proof digest, and memory limit. The separate Mathlib audit covers 11,660 reachable declarations. The archive contains the original checker reports, output streams and audit record, including the initial memory-limited attempts. [Proof receipt](minima-evidence.json) · [Original reports and logs](kernel-receipts.zip)

To repeat the calculation with Docker, build the `open-math-full-lean` image from the pinned verifier checkout. The command below allows 24 GiB per container, uses one Lean compilation thread and runs the six kernels in sequence. The recorded Linux run applies a per-process virtual-memory limit. Docker counts memory at the container level. [Pinned verifier](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7)

```sh
python3 verify.py /path/to/pnp.fun --kernel-memory-gib 24 --con-ron-jobs 2 --output local-replay.json
```

The numerical searches can be run separately. For example, `python3 pors.py 20 all --strict 3544` tests every possible strict improvement in PORS+FP, and `python3 pors.py 20 single` tests the full permissible byte interval with one layer. Run `python3 fors/search.py 20 --single` for the two one-layer FORS+C modes. In a separate SageMath 10.6 checkout of the pinned study, run `sage --preparse costs.sage`, then run the included Sage replay scripts with their corresponding witness JSON files.
