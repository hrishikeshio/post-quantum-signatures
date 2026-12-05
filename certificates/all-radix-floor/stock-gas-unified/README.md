# Unified uniform-layer stock gas minima

`StockGasMinima.results` proves the minimum byte size for each of the twelve combinations of query budget, layer scope and raw-cap choice. Every row holds both with fixed FORS+C grinding `z=a` and when any `z≥a` is allowed. It uses the stock vanilla FORS test, the PORS+FP clipped occupancy test and actual Octopus chooser, full-word capacity with a nonempty target layer, at most 10 million expected signing hashes and at most 189,168 modeled verifier gas. The raw verifier budget is optionally capped at 450 hashes. The modeled gas prices all calldata bytes as nonzero and excludes the 21,000 transaction base.

| Signing queries | Layer scope | Gas cap alone | Gas and raw caps |
| ---: | --- | ---: | ---: |
| 65,536 | Any positive count | 2,980 B | 2,980 B |
| 65,536 | Exactly one | 2,980 B | 2,980 B |
| 65,536 | At least two | 3,016 B | 3,016 B |
| 1,048,576 | Any positive count | 3,192 B | 3,288 B |
| 1,048,576 | Exactly one | 4,084 B | 4,084 B |
| 1,048,576 | At least two | 3,192 B | 3,288 B |

| Query and constraint | Attaining family | Bytes | Raw verifier hashes | Modeled gas | Expected signing hashes |
| --- | --- | ---: | ---: | ---: | ---: |
| q16, any or one | PORS+FP | 2,980 | 239 | 178,569 | 9,997,696 |
| q16, at least two | PORS+FP | 3,016 | 341 | 188,273 | 9,509,477 |
| q20, any or multiple, gas only | FORS+C | 3,192 | 509 | 186,234 | 9,922,654 |
| q20, any or multiple, both caps | FORS+C | 3,288 | 445 | 175,341 | 9,532,368 |
| q20, exactly one | FORS+C | 4,084 | 357 | 170,987 | 9,996,958 |

The additional grinding variable affects only signer cost in this stock model. Replacing any allowed `z` by `a` weakly decreases expected signing work and preserves the risk and verifier tests. At q20 with both caps, prior raw-cap lower bounds exclude cheaper FORS+C profiles with at least two FORS trees. The separate `k=1` exclusion extends the bound to the full model. The 3,288-byte witness is checked against the ties-to-even gas function used in the unified statement.

## Trust-zero replay

Use the pinned Lean 4.36.0 release, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Build the earlier stock joint-transfer sources with their replay wrapper, including the `gas16` step for `StockGasTransfer.olean`. The environment variables `STOCK_CACHE`, `STOCK_JOINT`, `STOCK_SINGLE`, and `STOCK_OUTPUT` select the toolchain and dependency directories.

```sh
STOCK_CPU=1 bash replay.sh all
```

The wrapper checks and compiles the included `RawBudget.lean` followed by the unified theorem at trust level zero. `RawBudget.lean` is the full earlier `StockMinimum.lean` enclosed in namespace `RawBudget`, with its original proof body preserved. The [source replay receipt](evidence.json) pins both files. Pass `joint` if the checked namespaced object is already present. The unified theorem is a trust-zero Lean composition. Separate earlier receipts cover the previously selected exports.

**Hrishikesh Huilgolkar (@hrishikeshio).** The proof composes the earlier stock q20 FORS+C lower bound, the stock single-tree and gas-only bounds, the all-k stock exclusion and the calibrated q16 transfer. [Stock q20 raw bound](https://github.com/hrishikeshio/post-quantum-signatures/tree/a734fcc3e79606d2d0bb55342ad8cf33ac72d67f/certificates/all-radix-floor/stock-fors-filter/formal) · [Stock single-tree and gas-only bounds](https://github.com/hrishikeshio/post-quantum-signatures/tree/fc4b1c26077e97bbc2d6648b01769bfb0ad91f52/certificates/all-radix-floor/stock-fors-single) · [Stock all-k and q16 gas transfer](https://github.com/hrishikeshio/post-quantum-signatures/tree/869c95373067c94e719b60d6fd849d15e62cdc73/certificates/all-radix-floor/stock-joint-transfer)

## Serialized replay

After the trust-zero build, point `STOCK_VERIFIER` to the protocol checkout at `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`, and point `STOCK_CERTIFICATES` to the parent certificate directory containing the earlier packages. Set `STOCK_CACHE` to the directory containing `toolchain` and `mathlib` and reuse the same `STOCK_OUTPUT`, `STOCK_JOINT` and `STOCK_SINGLE` build paths. The selected exporter and audit use only these pinned inputs.

```sh
STOCK_CPU=4 bash serialized.sh
```

The wrapper exports `StockGasMinima.results` and the pinned primitive and axiom names. The audit generates a fresh baseline from Init and the Mathlib imports found in the checked source set. It checks that the prior research theorems remain on the untrusted side of the import boundary. The six pinned executables then replay exactly that export on one CPU with a 24 GiB per-process virtual address-space limit and one CON worker.

All six release kernels accepted the same serialized export. [Selected proof receipt](minima-evidence.json) · [Fresh dependency audit](dependency-audit.json) · [Kernel logs](kernel-receipts.zip)

Run note. I added a source-pin guard while the original wrapper was still running. After all six checker processes exited successfully and the checker report was written, the wrapper exited with status 1 because Bash resumed at an offset in the modified script. The current wrapper passes `bash -n`. The receipt composer independently verified the passing report, exact source and export digests, audit digest, and every archived stream.
