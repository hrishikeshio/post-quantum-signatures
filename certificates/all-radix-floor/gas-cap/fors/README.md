# FORS+C bytes under the signer, verifier, and source gas caps

The exact all-radix search gives the following full-word minima with at most 10,000,000 expected signing hashes, 450 verifier hashes, and 189,168 calibrated EIP-7623 gas. The gas ceiling leaves the FORS+C minimum unchanged in every row, as confirmed by the separate runs that omitted only the gas ceiling.

| Queries | Layers | Forced zeros | Minimum bytes | `(h,d,k,a,z,w,l,S)` | Signer hashes | Verifier hashes | Source gas |
|---:|---|---|---:|---|---:|---:|---:|
| 65,536 | All, attained at one | `z=a` | 3,092 | `(13,1,10,16,16,35,25,632)` | 9,952,752 | 388 | 161,135 |
| 65,536 | All, attained at one | `z≥a` | 3,044 | `(13,1,9,17,20,18,31,375)` | 9,989,400 | 313 | 145,802 |
| 1,048,576 | All | `z=a` | 3,272 | `(24,2,7,18,18,16,32,344)` | 9,946,701 | 416 | 169,453 |
| 1,048,576 | All | `z≥a` | 3,256 | `(22,2,8,16,20,20,30,423)` | 9,555,062 | 441 | 174,052 |
| 1,048,576 | Exactly one | `z=a` | 4,084 | `(14,1,13,16,16,13,35,285)` | 9,996,958 | 357 | 170,987 |
| 1,048,576 | Exactly one | `z≥a` | 3,908 | `(13,1,12,17,19,18,31,364)` | 9,996,715 | 378 | 172,249 |

The pinned FORS+C verifier estimator uses `operations = verifier_hashes + 1`, the full decimal coefficients, and the greater of `40 × bytes` and `16 × bytes + rounded execution gas`. These totals assume all-nonzero calldata and exclude the 21,000 transaction base. For `z≥a`, the signer extension adds exactly `2 × (2^z − 2^a)` hashes to the source's `z=a` signer. [Pinned source](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6)

## Why the finite search is exhaustive

Write `u=h/d` and `e=l(w−1)−S`. The serialized size is `32+4d+16[h+(k−1)(a+1)+dl]`; the raw verifier work is `2+h+(k−1)(a+1)+d(e+2)`. The calldata floor limits all gas-feasible sizes to 4,729 bytes. For the all-layer runs, a known feasible witness in each regime gives a tighter initial byte ceiling. Every smaller size is covered. The signer cap bounds `u`, `a`, and `z` through their exponential work terms. The degenerate `k=1` case has effective occupancy exponent zero and needs `z≥128`, which exceeds the signer cap.

The search loops over every remaining integer `d,u,k,a,l` and all radices `w` with `w^l≥2^128` that can meet the signer bound. For each fixed-sum layer, deleting one digit proves its cardinality is at most `w^(l−1)`, so the rounded WOTS attempts are at least `w` and give a finite radix ceiling. The unrestricted composition count `C(e+l−1,l−1)` is an upper bound on the exact layer cardinality and increases with `e`. The byte-dependent gas cap and independent raw verifier cap supply the maximum `e`. For each radix, every deficit surviving that relaxed count is tested by the exact inclusion-exclusion coefficient. The smallest feasible deficit supplies a witness at the same byte length. The increasing signer cost of raising `z` means only the minimum secure `z≥a` needs testing. Directed interval arithmetic certifies the effective occupancy comparison, with a lower-bound filter that rejects only strict infeasibility.

## Reproduction

Run `python search.py 16 --terminals` and `python search.py 20 --terminals`. Add `--single` to restrict to one layer. Add `--no-gas-cap` to independently repeat the search with only the signer and verifier limits. The restricted high-query comparison can use `--single --no-gas-cap --ceiling 4084` because the fixed-mode witness meets that ceiling and the extended mode has a smaller feasible witness. At the smaller query budget the all-layer witnesses each have one layer.

`check_sage.py` checks the exact WOTS cardinality, bytes, raw verification, source execution and EIP-7623 gas, and signer work for all eight scope-tagged rows. Run it with `sage -python` after `sage --preparse costs.sage`, supplying the four three-cap JSON files and making the pinned Sage distribution the working directory. It asserts each upstream Git blob ID before replay and supplies the stated full-word length explicitly. [Sage results](sage-results.jsonl)

## Lean certificates

`GasCappedFors.minima` proves `IsLeast` for each query budget, forced-zero rule and layer scope in the table. `GasCappedFors.hyperMinima20` restricts the higher-query result to at least two layers. `GasCappedFors.lower` applies with any optional minimum layer count.

The lower proof uses the signer and verifier caps alone. It partitions the remaining tree parameters into monotone risk boxes and their complement. A bounded integer cost table closes the complement, with one exact fixed-sum word certificate for the two higher-query all-layer cases. One low-height single-tree risk endpoint uses monotonicity in the number of queries and a directed lower bound for one positive occupancy term. The upper proof establishes the exact word cardinality, expected signer work and gas, and a proved upper bound on the study's occupancy risk for each winning tuple. All minimizing witnesses meet the gas cap.

The independent FORS+C lower exclusions and exact winning profiles are included in the complete joint Lean theorem and its replay. [Complete Lean source](../CappedMinima.lean) · [Replay instructions](../README.md)
