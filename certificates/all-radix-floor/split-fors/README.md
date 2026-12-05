# Nonuniform FORS+C exclusion at the PORS+FP signature floors

**Hrishikesh Huilgolkar (@hrishikeshio)**

Under 10,000,000 expected signing hashes and 450 raw verification hashes, no nonuniform FORS+C signature reaches **2,792 bytes at 65,536 signing queries** or **2,984 bytes at 1,048,576 signing queries**. The inclusive search excludes a tie as well as every improvement. The result holds for stock vanilla FORS risk with `z=a`, effective FORS+C risk with `z=a`, and effective FORS+C risk allowing `z≥a`. The stock test is independent of `z`, so its extra-grinding case projects to `z=a` with weakly lower work. There is no gas limit in this comparison. The nonuniform PORS+FP witnesses therefore retain both joint minima. [PORS model and witnesses](../split-pors/README.md) · [Stock predicate and uniform reference](../stock-fors-filter/README.md)

| Signing queries | Inclusive byte ceiling | Signer/geometry cells | Stock secure cells | Effective fixed secure cells | Effective extended secure cells | Unresolved cells |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 65,536 | 2,792 | 44,208 | 0 | 1 | 3 | 0 |
| 1,048,576 | 2,984 | 53,438 | 0 | 0 | 2 | 0 |

Secure cells in the table satisfy the exact security test and the relaxed signer bound. They still have to meet the combined layer-work and verification budgets. The code covers all positive `k`, including `k=1`, and every positive number of hypertree layers.

## Finite exclusion

For each layer `i`, the height `uᵢ`, radix `wᵢ`, word length `Lᵢ`, and target digit sum may vary independently. Full capacity means `wᵢ^Lᵢ ≥ 2^128`. With `h=Σuᵢ`, `n=(k−1)(a+1)`, and digit deficit `eᵢ=Lᵢ(wᵢ−1)−Sᵢ`, the signature has `32+4d+16(h+n+ΣLᵢ)` bytes and takes `2+h+n+2d+Σeᵢ` verifier hashes. The signing count sums `2^uᵢ(Lᵢwᵢ+2)−1` and rounded word attempts for each layer, plus `(k−1)(3·2^a−1)+1+2·2^z`. These are the uniform model's work terms with individual layer parameters.

For each length, the least full-capacity radix lower-bounds tree work. The exact digit-sum word count is at most `C(eᵢ+Lᵢ−1,Lᵢ−1)` and at most `wᵢ^(Lᵢ−1)`. The first bound supplies a minimum deficit from the full signer ceiling. The second supplies at least `wᵢ` word attempts. Positive heights, the byte ceiling, and minimum possible layer work bound the number of layers, their lengths and their heights. The signer also forces `a≤z≤22`.

The risk depends only on the total height and few-time parameters. The stock classifier encloses the binomial expectation with directed integer rounding. The effective test uses the corresponding `k−1` moment and threshold `2^(z−128)`. It finds the smallest secure `z≥a`, since any increase only adds signer work. The finite-difference formula evaluates each binomial expectation exactly up to certified outward rounding. The screen increases precision if its interval straddles the threshold and reports an error if it cannot classify a case.

For each secure cell the integer recurrence minimizes a lower bound on `layer signing work + 5,000 × layer deficit` over every height and length allocation with the stated limits. The same tilt applied to the two cost caps gives an upper bound. Even the cheapest relaxed layer allocation exceeds it in every secure cell at either inclusive ceiling.

| Queries | `(h,d,k,a,z)` | Lower bound on tilted work | Upper bound from both caps |
| ---: | --- | ---: | ---: |
| 65,536 | `(19,2,7,18,20)` | 6,654,958 | 4,739,261 |
| 65,536 | `(20,2,7,18,18)` | 8,357,892 | 6,307,125 |
| 65,536 | `(21,2,8,15,20)` | 9,439,726 | 8,769,726 |
| 1,048,576 | `(20,2,8,17,19)` | 8,357,892 | 7,688,918 |
| 1,048,576 | `(22,2,8,16,20)` | 8,414,060 | 8,041,598 |

## Reproduction

Run `bash run.sh /path/to/new-output` with Python 3.10 or later. The search reuses `../split-pors/search.py` and `../stock-fors-filter/search.py`. Set `SPLIT_PORS_SEARCH` and `STOCK_FORS_SEARCH` to the corresponding paths if those directories are arranged differently. The runner regenerates the inclusive and strict results and checks them against the saved JSON. A dependency-free replay verifies every listed secure cell with positive binomial terms and a rigorous omitted-mass bound, then enumerates the two-layer allocations directly to recover its tilted work inequality. The exhaustive screen supplies coverage of the rejected cells.
