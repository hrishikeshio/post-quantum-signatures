# A strict FORS+C signature-size bound for nonuniform hypertrees

**Hrishikesh Huilgolkar (@hrishikeshio)**

Every feasible FORS+C signature is **larger than 2,792 bytes** at 65,536 signing queries and **larger than 2,984 bytes** at 1,048,576 signing queries. The bounds apply when signing takes at most 10,000,000 expected hashes and verification takes at most 450 raw hashes. PORS+FP signatures attain the two sizes. [Attaining signatures](../split-witness/README.md)

The theorem covers every nonempty list of layers, including a single tree. Each layer independently chooses its positive height, integer radix of at least two, positive word length and attainable target digit sum. Each word must have capacity for 128 bits. The number of FORS trees and the tree depth can be any positive integers. The number of grinding bits can equal or exceed the tree depth. The conclusion gives strict failure of both the study’s effective FORS+C occupancy test and the stock vanilla FORS occupancy test. The claim concerns these study predicates. [Theorem](SplitForsLower.lean) · [Feasibility and costs](Geometry.lean) · [Stock predicate](../stock-fors-single/StockFors.lean)

## Proof

The byte and work bounds imply at least 19 digits per WOTS word and a height of at most 15 for each layer. Together they bound the number of layers by eight or nine, depending on the query count. A separate argument rules out one FORS tree. [Word bounds](WordTable.lean) · [Geometry](Geometry.lean)

For two or more FORS trees, the proof checks sets of parameter values for which positive terms of the occupancy sum already exceed the risk threshold. Monotonicity extends each check to every smaller combination of total height, tree count, tree depth and grinding bits. For the rest, Lean verifies that the following corners cover every possibility and that every profile at or above a corner violates a cost bound. [Risk inequalities](RiskAtlas.lean) · [Coverage](Coverage.lean) · [Cost inequalities](Cone.lean)

| Signing queries | Risk boxes | Corners excluded directly by a cost cap | Corners excluded by combining signing and verification costs |
| ---: | ---: | ---: | ---: |
| 65,536 | 42 | 346 | 52 |
| 1,048,576 | 47 | 443 | 86 |

The combined cost bounds hold for all legal choices of the individual layers. Lean checks 9,885 integer inequalities for the first query count and 19,680 for the second. The proof source contains the complete finite tables. [Cost tables](CornerTable.lean) · [Coverage and cost theorem](CornerProof.lean)

## Reproduction

Use the Lean 4.36.0 Linux release at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the verifier at `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`. Place the pinned Lean archive beside its unpacked directory or supply its path in `RISK_ARCHIVE`. Use an available processor number in `RISK_CPU`. The independent kernel replay requires Python 3.11 or later and Bubblewrap.

```bash
out=/path/to/new-output
release=/path/to/lean-release
mathlib=/path/to/mathlib
verifier=/path/to/verifier
for stage in compile export audit kernels; do
  bash replay.sh "$stage" "$out" "$release" "$mathlib" "$verifier" || exit 1
done
```

The selected declaration is `SplitForsLower.exclusion`. The local trust-zero check reported only `propext`, `Classical.choice` and `Quot.sound`. The 36,294,710-byte serialized proof has SHA-256 `f7f2da7f47a7ce743a3635f7539bf00031649c7876ff4ff7baeec6ac7fb76246`. [Lean output](elaboration.log)

A fresh baseline built from Init and the pinned Mathlib imports covered 8,521 reachable declarations. The audit checked 335 declarations outside that trusted baseline. [Dependency and axiom audit](dependency-audit.json)

All six pinned release checkers accepted that same serialized proof, including Nanoda and the two CON checkers in verified mode. [Individual commands, runtimes and exit codes](kernels/report.json)
