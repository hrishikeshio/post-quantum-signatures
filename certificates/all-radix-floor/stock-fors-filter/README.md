# Stock Sage FORS filter with fixed FORS+C costs

**Hrishikesh Huilgolkar (@hrishikeshio)**

The stock FORS+C domain in this certificate uses at least two FORS trees (`k≥2`). The hypertree layer count `d` is independent of `k`, so the single-layer case `d=1` is included.

The stock Sage tuner maps `W+C_F+C` to its `FORS` security dispatcher. This search uses the resulting vanilla FORS expectation, while keeping FORS+C signature size and work with the fixed rule `z=a`. It covers every integer radix `w≥2`, positive chain length with `w^l≥2^128`, live target sum, and positive layer count dividing the total height. The two query budgets are 65,536 and 1,048,576. Every result uses at most 10,000,000 expected signing hashes.

## Exact FORS+C byte minima

The Wave 3 track uses the risk for the `k−1` transmitted FORS trees, multiplied by the probability of matching the forced zeros. The stock Sage filter tests the probability of matching all `k` trees. The two tests can disagree even with fixed `z=a`. For example, the 3,016-byte FORS+C case with `(h,k,a,z)=(20,7,18,18)` meets the track predicate at 65,536 queries. Under the stock rule, the first two collision terms alone already exceed the permitted risk. [Track predicate](https://github.com/MuncleUscles/post-quantum-signatures/blob/ba8126c3bc2da9c6104bcfa6611c2565561c53c8/README.md#L28-L32) · [Stock dispatch](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L837-L856) · [Stock probability formula](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage#L90-L137)

`Raw` caps verification at 450 raw hashes. `Both` adds the 189,168 calibrated gas limit. `Gas` applies the calibrated gas limit without a separate raw-hash limit. Gas uses all-nonzero EIP-7623 calldata and the pinned per-operation decimal regression, excluding the 21,000 transaction base. FORS+C charges one operation beyond the raw hash count.

| Signing queries | Caps | Any layers | At least two layers | Exactly one layer |
| ---: | --- | ---: | ---: | ---: |
| 65,536 | Raw | 3,176 | 3,176 | 3,188 |
| 65,536 | Both | 3,176 | 3,176 | 3,188 |
| 65,536 | Gas | 3,080 | 3,080 | 3,188 |
| 1,048,576 | Raw | 3,288 | 3,288 | 4,084 |
| 1,048,576 | Both | 3,288 | 3,288 | 4,084 |
| 1,048,576 | Gas | 3,192 | 3,192 | 4,084 |

Each any-layer FORS+C witness has two layers. The any-layer lower bound therefore also applies to the two-or-more-layer scope and is attained there.

| Queries | Caps and scope | Bytes | `(h,d,k,a,w,l,S)` | Signing hashes | Raw | Gas |
| ---: | --- | ---: | --- | ---: | ---: | ---: |
| 65,536 | Raw/Both, any or at least two | 3,176 | `(22,2,7,18,20,30,420)` | 9,983,115 | 442 | 172,966 |
| 65,536 | Gas, any or at least two | 3,080 | `(22,2,7,18,27,27,519)` | 9,943,841 | 508 | 184,248 |
| 65,536 | All cap regimes, one | 3,188 | `(14,1,9,17,10,39,247)` | 9,989,862 | 266 | 138,978 |
| 1,048,576 | Raw/Both, any or at least two | 3,288 | `(24,2,8,16,20,30,422)` | 9,532,368 | 445 | 175,341 |
| 1,048,576 | Gas, any or at least two | 3,192 | `(24,2,8,16,27,27,522)` | 9,922,654 | 509 | 186,234 |
| 1,048,576 | All cap regimes, one | 4,084 | `(14,1,13,16,13,35,285)` | 9,996,958 | 357 | 170,987 |

## Combined with PORS+FP

The PORS+FP dispatcher and admissibility model are unchanged. Combining these FORS+C results with the separately established PORS+FP minima gives the following winners.

| Signing queries | Caps | Any layers | At least two layers | Exactly one layer |
| ---: | --- | --- | --- | --- |
| 65,536 | Raw | 2,792 PORS+FP | 2,792 PORS+FP | 2,980 PORS+FP |
| 65,536 | Both | 2,980 PORS+FP | 3,016 PORS+FP | 2,980 PORS+FP |
| 65,536 | Gas | 2,980 PORS+FP | 3,016 PORS+FP | 2,980 PORS+FP |
| 1,048,576 | Raw | 3,000 PORS+FP | 3,000 PORS+FP | 3,764 PORS+FP |
| 1,048,576 | Both | 3,288 FORS+C | 3,288 FORS+C | 4,084 FORS+C |
| 1,048,576 | Gas | 3,192 FORS+C | 3,192 FORS+C | 4,084 FORS+C |

At the larger query budget, the stock predicate raises the combined any-layer minimum under both limits from 3,272 bytes under the effective fixed-zero predicate to 3,288 bytes. With only the gas limit on verification, the combined minimum remains 3,192 bytes. One-tree PORS+FP is infeasible at that budget under the calibrated gas cap. [PORS+FP raw-cap certificate](../pors/RESULTS.md)

The minimum-gas objective is evaluated separately. [Minimum-gas results](GAS.md)

With only the 10-million-hash signer limit, the same PORS+FP signatures attain the minimum under both FORS security conventions. Changing the FORS rule can only exclude FORS candidates. The all-layer minima are 2,536 and 2,732 bytes. With one tree, they are 2,932 and 3,764 bytes. [All-layer proof](../signer-only/README.md) · [One-tree proof](../signer-only-single/README.md)

## Enumeration and exact risk decision

Write `R ∼ Bin(q,2^-h)` and `A=2^a`. The stock condition is `E[(1-(1-1/A)^R)^k]≤2^-128`. The effective fixed-zero condition replaces the integrand with `2^-a·(1-(1-1/A)^R)^(k-1)`. The stock integrand is at least the effective one for `R≥1`. Both vanish at zero in the searched domain `k≥2`.

The classifier first sums downward-rounded positive terms at `q' = min(q,64·2^h)`. Coupling `Bin(q',2^-h)` and `Bin(q,2^-h)` shows that this is a lower bound at the requested query count. For cases the prefix cannot decide, expand the integrand by the binomial theorem. The `j`-th moment is `(1−2^-h+2^-h·(1−1/A)^j)^q`. Directed integer exponentiation bounds each moment, and the alternating sum combines the correct endpoints. The recorded decisions are separated from the threshold by more than `2^-28` of the threshold. Witness replay also uses a positive-term sum with a geometric upper bound on the remaining binomial mass.

Size bounds `d`, `l`, and the positive FORS node count `(k−1)(a+1)`. The signer cap bounds the layer depth and `a`. Removing the last digit injects each WOTS target slice into the first `l−1` digits, so grinding takes at least `w` attempts. The tree and signer formulas then give a finite upper bound for `w`. Before exact digit counts, the search relaxes a deficit `e` to the number of weak compositions `C(e+l−1,l−1)`. It skips a shape only when necessary work, size, raw hashes, calibrated gas, or a certified risk inequality excludes it. Remaining digit coefficients are counted by inclusion–exclusion. The verifier cap makes the raw-only model finite even before finding an incumbent, and `40·bytes≤189168` bounds either gas regime. A witness supplies the inclusive byte ceiling for the minimum. The strict replays exclude every smaller size independently of incumbent updates.

The certificate evaluates the mathematical stock expectation across the full-word parameter domain. The Sage tuner's built-in grid and other defaults are outside this enumeration. The tables report exhaustive integer calculations. The linked Lean theorems cover the stock-predicate rows identified below. An independent bounded-digit dynamic program and directed probability check verify every witness. The results apply to the study's mathematical cost and probability model.

The 3,288-byte stock FORS+C minimum at 1,048,576 queries now also has a standalone Lean proof. It covers all radices and every positive layer count with the 450-hash verification limit, with or without the additional 189,168-gas cap. [Universal lower bound and attaining witness](formal/README.md)

## Running the checks

Use the study checkout at `00d4244949b27dd5e419d988037f55918b8aa7a6`. The search checks the pinned source digests and uses the sibling `../../all-radix-gas/fors` integer helpers.

```sh
python3 search.py --study-dir /path/to/pinned-study --output results.json
python3 verify.py
sage -python replay_sage.py --study-dir /path/to/pinned-study --minimum-gas minimum-gas.json
```

SageMath 10.6 ran the pinned stock dispatcher and cost functions for all 12 size-minimum rows and four gas-minimum rows, with the full-word WOTS length supplied explicitly. The study code reported 128 security bits for every row and reproduced every signature size, signer count, verifier count and gas figure. The Sage report caps security at the 128-bit hash width. The integer certificate supplies outward-rounded risk bounds. [Sage output](sage-results.jsonl) · [Integer verification](verification.json) · [Parameters and search counts](results.json)

For the eight-tree geometry at 1,048,576 queries, a separate Lean theorem certifies the stock risk bound and the exact costs of the 3,288-byte and 3,800-byte witnesses. The native artifact passed all six hosted kernels. [Formal witness PR](https://github.com/MuncleUscles/post-quantum-signatures/pull/153) · [Hosted proof check](https://github.com/MuncleUscles/post-quantum-signatures/actions/runs/47542414671)

At 1,048,576 queries with signing capped at 10 million hashes and gas capped at 189,168, a single tree needs at least 4,084 bytes. Its witness needs 357 verifier hashes, so imposing the 450-hash cap gives the same single-tree floor. When multiple layers are allowed and gas is the only verifier limit, the exact floor is 3,192 bytes. Its two-layer witness uses 509 hashes. These statements include both stock FORS+C with fixed grinding and PORS+FP. All six standalone checkers accepted the combined theorem. [Proof, witnesses and checker receipts](../stock-fors-single/README.md)

## Coverage of every positive FORS tree count

The original enumeration starts at two FORS trees. A subsequent proof rules out one FORS tree at every signature size, for any positive query count, under either the 450-raw-hash or the 189,168-modeled-gas limit. Thus the size tables under Raw, Both and Gas also cover every positive FORS tree count. The full-word joint raw-cap minima have a separate six-kernel certificate for all positive tree counts and all uniform layer counts including one. [One-FORS-tree proof and verifier budgets](../stock-one-fors/README.md) · [All-layer and one-layer minima](../stock-joint-transfer/README.md) · [Extra FORS grinding](../stock-extra-grind/README.md)
