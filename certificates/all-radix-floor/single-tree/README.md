# Exact SPHINCS− signature bytes with one tree

With exactly one hypertree layer, the least signature size across full-word WOTS+C with FORS+C or PORS+FP is **2,980 bytes at 65,536 signing queries** and **3,764 bytes at 1,048,576 queries**. The caps are 10,000,000 expected signing hashes and 450 verifier hashes. Both minima are attained by PORS+FP at height 14.

| Signature bytes B | Verifier hashes H | Source-calibrated EIP-7623 gas G | Expected signer hashes | Signing queries q | Parameters (k, a, w, l, S, m) |
|---:|---:|---:|---:|---:|:---|
| 2,980 | 239 | 178,569 | 9,997,696 | 65,536 | (9, 17, 8, 43, 206, 118) |
| 3,764 | 315 | 215,000 | 9,967,629 | 1,048,576 | (13, 16, 12, 36, 281, 170) |

`SingleBytes.minima` states that each reported value is the least member of its feasible set. The same theorem includes a construction and the exclusion of every smaller signature. It quantifies over all positive tree heights, all integer radices at least two, every positive length with `w^l ≥ 2^128`, and every attainable digit sum. The FORS branch allows every `z ≥ a`, charging two hashes per grinding attempt. The PORS branch counts favorable subsets on the canonical left-filled tree and implements the study’s first-qualifying Octopus cutoff with a forced twentieth return.

The arithmetic models the study’s classical binomial predicates, exact rational cutoff arithmetic, and uniform full-word digit grinding. The natural-number cutoff starts at zero if the mathematical starting expression is negative and requires a positive starting CDF; both attaining tuples have positive starts. The result applies to these stated costs and predicates. [Study](https://ethresear.ch/t/sphincs-minus-efficient-stateless-post-quantum-signature-verification-on-the-evm/25165) · [Upstream parameter model](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6)

SageMath 10.6 reproduced all five columns for both witnesses using the pinned study’s byte, signing, verification, execution-gas and calldata routines. The replay supplies each full-word chain count explicitly. With all signature bytes priced as nonzero and the 21,000 transaction base excluded, the two signatures use 488 and 611 calibrated operations, giving 130,889 and 154,776 execution gas. The larger witness exceeds the separate 189,168-gas envelope. The byte minima in the table use the two hash caps.

## What the proof adds

PR 137 reported precisely these one-tree numbers from an exhaustive integer search. Its independent `IsLeast` theorem selected the minimum over all layer counts, yielding the smaller two-layer values 2,792 and 3,000. Its attached single-tree certificate established the lower bounds 2,804 and 3,012 with unlimited verifier work. The present proof establishes exact optimality of the one-tree values with both work caps in Lean. PR 133 studied the height-14 signing window under separate target-layer and radix conditions. [PR 137](https://github.com/MuncleUscles/post-quantum-signatures/pull/137) · [PR 133](https://github.com/MuncleUscles/post-quantum-signatures/pull/133)

The FORS proof covers all smaller candidates with 20 and 18 insecure endpoints for the two query budgets. The PORS proof initially reduces the smaller-budget violations to 15 rows and the larger-budget violations to 37. At the larger budget those rows have four tree geometries. Four explicit lower sums using 768-bit directed binomial arithmetic prove that every one is insecure. At the smaller budget the remaining row and cutoff pairs give 42 signer contradictions, two failures of the cutoff gas ratio, one WOTS coefficient exclusion, and one case in which the source stops earlier. For the latter, cutoff 123 already satisfies the ratio at the minimum possible hypertree work, ruling out cutoff 124.

## Replay

All six pinned kernels accepted the same 47,281,979-byte proof export. The audit checked 10,171 reachable declarations and found only `propext`, `Classical.choice` and `Quot.sound`. The original evidence combined five fresh kernel runs with an independent con-ron pass on the same proof. A second sequential Docker replay then passed all six kernels, and an independent fresh Mathlib export confirmed the same baseline digest. [Direct replay and fresh audit](direct-six-fresh-audit.json) · [Original receipts](recovery/composite-evidence.json)

The standalone source is `SingleMinima.lean`. On Linux with Docker, the pinned `open-math-full-lean` image, and the verifier repository checked out at `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`, run the following command.

```sh
python3 verify.py /path/to/pnp.fun --source SingleMinima.lean \
  --theorem SingleBytes.minima --kernel-memory-gib 12 --output minima-evidence.json
```

To recheck the reported gas and work, use SageMath 10.6 from a checkout of `nconsigny/EVM-SPHINCs-Parameters` at `00d4244949b27dd5e419d988037f55918b8aa7a6`. Run `sage --preparse costs.sage`, followed by `sage -python /path/to/check_sage.py`. The expected output is in `sage-results.jsonl`.

The verifier exports the theorem, checks it in the six pinned kernels, and compares reachable declarations and axioms to a fresh pinned Mathlib baseline. The standalone profile allows 12 GiB each for con-leche and con-ron, keeps the other kernels at 4 GiB, and runs con-leche's verified declaration fold with one worker. The replay report records the source and export hashes, kernel versions, reachable declarations and axioms. [Verifier source](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7)
