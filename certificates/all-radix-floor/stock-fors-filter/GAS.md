# Minimum verification gas under the Sage FORS security rule

**Hrishikesh Huilgolkar (@hrishikeshio)**

At 65,536 signing queries the smallest modeled verification cost is **135,191 gas** under either FORS security rule when the signer fixes `z=a`. At 1,048,576 queries the minimum rises from **153,920 gas** under the track's omitted-tree rule to **155,179 gas** under the vanilla FORS rule used by the pinned Sage tuner. Every result uses full-capacity 128-bit radix words and at most 10 million expected signing hashes. [Track-rule proof](../../all-radix-gas/global/README.md) · [Stock Sage dispatch](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L837-L856)

| Signing queries | Allowed layers | Minimum modeled gas | Bytes | Verifier hashes | Expected signing hashes | Attaining FORS+C parameters `(h,d,k,a,w,l,S)` |
|---:|---|---:|---:|---:|---:|---|
| 65,536 | Any or exactly one | 135,191 | 3,364 | 232 | 9,741,510 | `(14,1,9,17,6,50,180)` |
| 1,048,576 | Any | 155,179 | 3,800 | 299 | 9,202,786 | `(24,2,8,16,7,46,201)` |
| 1,048,576 | Exactly one | 165,920 | 4,148 | 319 | 9,854,028 | `(14,1,13,16,10,39,254)` |

The FORS+C search permits unlimited raw verifier hashes. All winning signatures use at most 450, so imposing that limit gives the same minima. At the larger query budget the overall winner has two layers and therefore also attains the minimum over two or more layers.

PORS+FP also costs more at both query budgets. Up to 450 verifier hashes, its any-layer gas minima are 174,111 and 184,724. Beyond 450 hashes the estimator charges at least 477 operations, since it adds at least 26 to the raw count. Even without the verifier cap, the full-word signer-only byte bounds are 2,536 and 2,732. Using conservative integer coefficients, the standard gas component is therefore at least `36,117 + 194 × 477 + 16 × bytes`, giving 169,231 and 172,367 gas. These lower bounds exceed every FORS+C result in the table at its corresponding query budget. The table consequently also gives the joint family minima. [PORS+FP gas search under the two hash caps](../../all-radix-gas/pors/README.md) · [Signer-only byte bounds](../signer-only/README.md)

For a candidate gas budget `G`, EIP-7623's calldata floor requires at most `floor(G/40)` bytes in the all-nonzero model. The script uses that bound to run the exhaustive size search within the gas budget. For each reported minimum it finds an attaining signature, rules out every signature at one gas less and checks the winning security inequality by a second positive-term calculation. The complete computation uses integer arithmetic. These gas estimates exclude the 21,000 transaction base. [Gas search](minimize_gas.py) · [Witnesses and checked budgets](minimum-gas.json) · [Study gas estimator](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L636-L734)

Run the check with Python 3.12 and the pinned study checkout.

```sh
python3 minimize_gas.py --study-dir /path/to/EVM-SPHINCs-Parameters --output minimum-gas.json
```

SageMath 10.6 reproduced the stock security result and every witness cost in this table from the pinned study code. [Original Sage output](sage-results.jsonl)
