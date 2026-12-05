# How small can a mixed-layer PORS+FP signature be at 189,168 modeled gas?

**Hrishikesh Huilgolkar (@hrishikeshio)**

With at least two layers and at most 10,000,000 expected signing hashes, the smallest mixed-layer PORS+FP signatures are **2,984 bytes at 65,536 signing queries** and **3,320 bytes at 1,048,576 queries**. Both remain the minima when a separate 450-raw-hash cap is imposed. Each witness also has the least modeled verification gas at its minimum size.

| Signing queries | Uniform-layer minimum | Mixed-layer minimum | Raw verifier hashes | Charged operations | Modeled verifier gas | Expected signing hashes |
|---:|---:|---:|---:|---:|---:|---:|
| 65,536 | 3,016 B | 2,984 B | 348 | 542 | 189,120 | 9,854,811 |
| 1,048,576 | 3,544 B | 3,320 B | 316 | 508 | 187,893 | 9,975,560 |

The lower-query example uses `(k,a,m)=(9,13,83)` and layers `(u,w,L,S)=(12,16,32,357),(12,12,36,292)`. The higher-query example uses `(10,12,86)` and `(13,10,39,251),(14,8,43,213)`. The signer and raw limits and the gas calculation use the same conventions as the full-word mixed-layer study. The gas estimate includes nonzero signature calldata and excludes the 21,000 transaction base. [Earlier uniform bounds](../gas-cap/README.md) · [Uncapped mixed-layer model](../split-pors/README.md)

Allowing a single layer changes the lower-query PORS+FP answer to **2,980 bytes**, with 239 raw hashes and 178,569 modeled gas. At the higher query count the one-layer PORS+FP family cannot satisfy the gas cap. These one-layer cases use the previously verified original model because a one-layer signature has only one set of WOTS+C parameters. [Single-layer gas-only result](../gas-only/README.md)

## Reproduction

Run `python3 -B replay.py` from this directory, using Python 3.12 or later. The replay compares a range-minimum index and a direct enumeration of every permitted right-layer option. It repeats the complete search with and without the raw cap, and recalculates the attaining signatures through the independent digit, chooser and moment recurrences. [Exact records](results.json)

For each possible signature size the search inverts the calibrated price to find the largest number of charged operations. Subtracting the known Octopus and Merkle overhead bounds the remaining sum of WOTS chain deficits. In the gas-only run the initial per-layer length bounds use the loosest possible raw allowance at zero bytes; the size search starts without any previous raw-cap byte minimum. The finite integer constraints bound all positive layer counts and heights, integer radices, full-capacity lengths and attainable targets in the study extension. The reachable depth and chooser cutoffs are checked before testing the exact layer pairs. Both searches assert the reported witnesses satisfy an upper bound on clipped occupancy risk.

For the same size, height and few-time shape, the gas bill increases with the combined layer deficit. A left-layer option fixes an interval of right-layer signing costs under both the overall work cap and the original first-acceptable cutoff rule. The indexed search returns the least right-layer deficit in that interval, breaking ties on signer work. The direct join checks every right-layer option in the same interval. Any surviving depth above two or unresolved security interval is recorded and prevents the replay from certifying the result.

## Combined minima over PORS+FP and FORS+C

The following rows permit any number of layers starting at two. All rows use the 189,168 modeled-gas and 10,000,000 signer-hash limits. Each reports the lowest modeled gas among signatures at the smallest byte size for that row. [FORS+C enumeration and independent witness arithmetic](../split-fors-gas/README.md) · [Machine-readable comparison](combined.json)

| Signing queries | Verification limits | FORS rule | Winning family | Bytes | Modeled gas | Raw hashes | Signing hashes |
|---:|---|---|---|---:|---:|---:|---:|
| 65,536 | Gas and 450 raw hashes | Stock vanilla | PORS+FP | 2,984 | 189,120 | 348 | 9,854,811 |
| 1,048,576 | Gas and 450 raw hashes | Stock vanilla | FORS+C | 3,272 | 176,056 | 450 | 9,893,659 |
| 65,536 | Gas only | Stock vanilla | PORS+FP | 2,984 | 189,120 | 348 | 9,854,811 |
| 1,048,576 | Gas only | Stock vanilla | FORS+C | 3,192 | 186,234 | 509 | 9,922,654 |
| 65,536 | Gas and 450 raw hashes | Effective, z=a | PORS+FP | 2,984 | 189,120 | 348 | 9,854,811 |
| 1,048,576 | Gas and 450 raw hashes | Effective, z=a | FORS+C | 3,256 | 172,692 | 434 | 9,976,582 |
| 65,536 | Gas only | Effective, z=a | PORS+FP | 2,984 | 189,120 | 348 | 9,854,811 |
| 1,048,576 | Gas only | Effective, z=a | FORS+C | 3,192 | 186,234 | 509 | 9,922,654 |
| 65,536 | Gas and 450 raw hashes | Effective, z≥a | PORS+FP | 2,984 | 189,120 | 348 | 9,854,811 |
| 1,048,576 | Gas and 450 raw hashes | Effective, z≥a | FORS+C | 3,224 | 173,151 | 439 | 9,975,098 |
| 65,536 | Gas only | Effective, z≥a | FORS+C | 2,984 | 186,401 | 527 | 9,978,308 |
| 1,048,576 | Gas only | Effective, z≥a | FORS+C | 3,144 | 187,602 | 520 | 9,952,802 |

At 65,536 queries the one-layer PORS+FP witness takes 2,980 bytes, four fewer than the best multi-layer profiles. At 1,048,576 queries every joint winner above has two layers. A one-layer FORS+C signature takes 4,084 bytes under the stock or fixed effective rule and 3,908 bytes with extended effective grinding at that query count. [Uniform one-layer cases](../gas-only/README.md) · [Single-layer stock comparison](../stock-fors-single/README.md)
