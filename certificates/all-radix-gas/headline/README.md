# Exact gas minima for the track’s headline formula

Hrishikesh Huilgolkar (@hrishikeshio)

`HeadProblem.headline_minima` proves that the following two signatures attain the minimum under the raw-hash EIP-7623 formula. For every eligible FORS+C or PORS+FP parameter set, it proves that a lower gas cost is impossible. The signer budget is 10,000,000 expected hashes and the verifier budget is 450 raw hashes. Each least-element statement holds for the fixed and extended FORS+C forced-zero rules. The word has full 128-bit capacity. The proof includes every integer radix and positive layer count, including single trees. [Lean theorem](HeadlineGas.lean) · [Replay report](HeadlineGas-evidence.json)

| Signing queries | Bytes | Raw verifier hashes | Headline gas | Expected signing hashes | Source-calibrated gas |
|---:|---:|---:|---:|---:|---:|
| 65,536 | 3,188 | 208 | 127,520 | 9,980,271 | 175,877 |
| 1,048,576 | 3,672 | 272 | 147,693 | 8,717,353 | 188,088 |

Both winners use PORS+FP. The first uses h=14, d=1, k=9, a=17, w=5, l=56, target sum 160 and cutoff 118. The second uses h=26, d=2, k=9, a=14, w=6, l=50, target sum 180 and cutoff 92. In the headline formula the estimated execution gas is the nearest-even rounding of 36117.58 + 194.204H, where H counts raw verifier hashes. The total is the greater of 40B and 16B plus execution gas for B all-nonzero signature bytes. The study’s pinned Sage estimator adds scheme-specific operations to H. The final column replays that estimator at the **same** parameter sets. The two models exclude the 21,000-gas transaction base. [Study cross-check](../source-gas-check.jsonl) · [Complete source-calibrated optima](../global/README.md)

The lower-bound proof first excludes FORS+C using a bound on the difference between the two gas formulae. For PORS+FP, the clipped binomial security predicate and the work and size bounds reduce the space to 17 rows at the smaller query budget and 48 at the larger one. The remaining checks use 20 exact Octopus count bounds across five tree geometries. They compare the true signer cost, the actual cutoff rule and the cardinality of the finite set of fixed-sum WOTS words. The two upper witnesses use the same general tree, selection rule and feasible set. These conclusions concern the study’s classical predicate and uniform-digit model. [Underlying upper witnesses](../lean/headline/witness-report.json) · [Geometry](../lean/headline/geometry-report.json) · [Risk bounds](../lean/headline/risk-report.json)

The standalone theorem exceeds the track’s native artifact size limit. The replay compiles and exports the theorem and checks its reachable declarations and axioms against the pinned Mathlib baseline. From this directory, with the pinned verifier checkout and image available as in the source-calibrated reproduction instructions, run the following command. The report records the memory profile and the exact source and export digests.

```sh
python3 verify_headline.py /path/to/pnp.fun --kernel-memory-gib 12 --output local-replay.json
```
