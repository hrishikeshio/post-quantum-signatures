# Signature-size floors under the SPHINCS− study model

**Hrishikesh Huilgolkar (@hrishikeshio)**

Under a cap of 10,000,000 expected signing hashes and 450 verification hashes, the smallest full-word signatures across FORS+C and PORS+FP in the original equal-layer model are **2,792 bytes at 65,536 signing queries** and **3,000 bytes at 1,048,576 queries**. Both are two-layer PORS+FP signatures. A standalone Lean theorem, replayed in all six pinned kernels, proves these minima across all integer radices, positive layer counts dividing the height, positive word lengths with 128-bit capacity, and attainable WOTS+C target sums. The [formal global theorem and six-kernel replay](global/README.md) cover the combined minima. Independent exhaustive calculations for each family are in [pors](pors/RESULTS.md) and [fors](fors/RESULTS.md).

Allowing each layer to choose its own height, radix, word length and target sum preserves the **2,792-byte** floor at the lower signing volume and reduces the higher-volume floor to **2,984 bytes**. [Mixed-layer theorem, attaining signatures and replay](split-universal/README.md)

| Signature family | Queries | Bytes | Layers | Radix | Chains | Target sum | Signing hashes | Verification hashes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| PORS+FP | 65,536 | 2,792 | 2 | 24 | 28 | 480 | 9,698,479 | 449 |
| PORS+FP | 1,048,576 | 3,000 | 2 | 22 | 29 | 450 | 9,903,881 | 450 |
| FORS+C, z=a | 65,536 | 3,092 | 1 | 35 | 25 | 632 | 9,952,752 | 388 |
| FORS+C, z=a | 1,048,576 | 3,272 | 2 | 16 | 32 | 344 | 9,946,701 | 416 |

The PORS witnesses use (height, k, a, Octopus cutoff) = (24, 9, 13, 83) and (24, 8, 16, 95). In FORS+C, restricting to two or more layers raises the first floor to 3,144 bytes. Allowing z≥a with two hash calls per grinding attempt gives FORS+C floors of 3,044 and 3,256 bytes.

## Exactly one tree

With both hash caps enforced and d fixed to one, the full-word minima across the two families are **2,980** and **3,764 bytes**. Both are PORS+FP signatures with h=14. These are a separate minimization from the all-layer result.

| Queries | Bytes | k | a | Radix | Chains | Target sum | Octopus cutoff | Signing hashes | Verification hashes |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 65,536 | 2,980 | 9 | 17 | 8 | 43 | 206 | 118 | 9,997,696 | 239 |
| 1,048,576 | 3,764 | 13 | 16 | 12 | 36 | 281 | 170 | 9,967,629 | 315 |

The standalone Lean theorem proves both exact one-tree minima under the two hash caps. Its six-kernel replay checks the attaining signatures and excludes every smaller one. The earlier theorem in `single.json` proves 2,804 and 3,012-byte lower bounds even with unlimited verifier work. [Exact single-tree theorem, modeled gas and replay](single-tree/README.md)

## Adding the calibrated gas budget

Keeping both hash limits and adding a 189,168-gas ceiling changes the all-layer minimum to 2,980 and 3,256 bytes with extended FORS+C grinding. Under the source's fixed FORS+C grinding rule the larger-query floor is 3,272 bytes. [Gas-constrained one-tree and hypertree results](gas-cap/README.md)

## Verifier gas as the sole verification limit

With a 189,168-gas verification ceiling and a 10,000,000-hash signer ceiling, the all-layer minima are 2,980 and 3,160 bytes with extended FORS+C grinding. The latter signature uses 501 verifier hashes. [Complete gas-only results and proof](gas-only/README.md)

## Signer budget with unrestricted verification

Removing the 450-hash verifier cap gives full-word minima of 2,536 and 2,732 bytes. The two attaining signatures use 4,335 and 4,297 verification hashes. The Lean theorem covers the two families and every positive layer count. [Exact signer-only minima, Sage costs and replay](signer-only/README.md) Restricting to exactly one tree gives 2,932 and 3,764 bytes at the same query budgets. [Exact single-tree signer-only proof](signer-only-single/README.md)

## Independently chosen layer parameters

Six local checkers accepted the Lean proof that every feasible signature has at least 2,792 or 2,984 bytes at the respective query budgets, even when layers choose their heights, radices, lengths and targets independently. The theorem constructs PORS+FP witnesses at both sizes and proves that FORS+C exceeds each size under either study occupancy predicate. A separate Lean theorem proves that the least modeled verifier gas at those sizes is 205,469 and 211,454, respectively. [Size theorem and checker receipts](split-universal/README.md) · [Gas theorem](split-gas-at-minimum-size/README.md) · [Independent PORS+FP enumeration](split-pors/README.md)

## Reproduce the exhaustive calculation

Run `python3 verify.py` here with Python 3.12 or newer and normal assertions enabled. The calculations use the standard library. They bound the search using the cost and capacity inequalities, certify the clipped-risk inequality at both attaining PORS tuples using an upper bound from factorial moments, and count every feasible strict improvement. The FORS audit uses outward-rounded probability intervals. The PORS audit uses downward-rounded positive terms for exclusions and integer Octopus subtree counts for the final candidates. No numerical tolerance decides an inequality.

The article rounds the chain count up to cover 128 bits. The pinned Sage helper uses floor division. Under the mathematical floor rule, the minima are 2,760 and 2,936 bytes across all layers and 2,948 and 3,732 bytes with one layer. Each of the four winners has less than 128 bits of word capacity. All six standalone proof kernels accepted the theorem. [Floor-length proof, Sage results and replay](floored-length/README.md)

## What the six kernels verify

| Bundle in `lean/` | Selected theorem | Scope |
|---|---|---|
| `single.json` | `SingleTree.result` | All full-word single-tree PORS+FP signatures require at least 2,804 bytes at 65,536 queries and 3,012 bytes at 1,048,576 queries, even with unlimited verifier work. Uses the full clipped binomial predicate. |
| `fors.json` | `ForsRisk.fors_floor` | All full-word FORS+C cases with z≥a and both hash caps require at least 2,796 and 3,016 bytes. This rules out the entire family below both combined floors, including single trees. |
| `cdf.json` | `PorsCdf.both` | Exact Octopus favorable subset counts at thresholds 82 and 83 for the smaller query budget and 94 and 95 for the larger. The proof decodes leaf subsets in the respective left-filled trees. |
| `radix.json` | `PorsRadix.result` | Every PORS candidate of at most 3,096 bytes falls in one of four finite layer/radix bands. All full-word radices above 113 and all layer counts above four are excluded. |
| `witness.json` | `RadixWitness.result` | The two PORS witnesses satisfy their exact risk inequalities and their cost identities at the given Octopus thresholds and favorable subset counts. The risk proof imports the exact credited artifact from PR 134. |
| `lower.json` | `PorsLower.result` | A strict lower bound from downward-rounded partial binomial sums excludes a parameter set for the full clipped risk. |

Each bundle has a matching six-kernel report in `lean/reports/`. Run `bash lean/recheck.sh PROTOCOL_CHECKOUT TRACK_MAIN_CHECKOUT RESEARCH_CHECKOUT` with the pinned verifier Docker image available. The [complete proof](global/README.md) joins the quantified lower bounds and concrete witnesses under the same chooser, WOTS layer counts, signer and verifier definitions. The separate FORS-only and single-tree-only exact minima in the tables also have executable exhaustive checks. The selected theorem in the upstream submission is the first row.

## Model and prior results

The scope is the study's classical occupancy predicates, the study's uniform independent WOTS radix-digit model, and the specified expected hash costs. A concrete arbitrary-radix digest encoding must justify that sampling model separately. A FORS+C signature with one omitted tree fixes its a-bit index, hence z≥a. The degenerate case k=1 leaves zero message-dependent trees and risk 2^(-z); the signer cap forces z≤22 and excludes this case immediately. Calibrated gas optimization, implementation measurements, and a full security reduction are outside the result. [Security model](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage) · [FORS+C deployment analysis](https://github.com/nconsigny/SPHINCs-/blob/213a5539ddffb3d1678d15ac9fed3e0299237931/docs/SECURITY-ANALYSIS.md)

The PORS geometries and risk certificates come from Hrishikesh Huilgolkar's earlier PR 134. TheBarLab reported the 3,272-byte FORS+C row, je26 compared FORS+C floors on twelve radices, and PASdeco reported a 3,092-byte single-tree candidate at radix 36. The improvements here are the smaller PORS witnesses, the exhaustive exclusion of smaller signatures, and the formal bounds listed above. [PR 134](https://github.com/MuncleUscles/post-quantum-signatures/pull/134) · [PR 128](https://github.com/MuncleUscles/post-quantum-signatures/pull/128) · [PR 131](https://github.com/MuncleUscles/post-quantum-signatures/pull/131) · [PR 135](https://github.com/MuncleUscles/post-quantum-signatures/pull/135)

To repeat the source cross-checks, check out EVM-SPHINCs-Parameters at `00d4244949b27dd5e419d988037f55918b8aa7a6`. Run `python3 study/check_octopus.py /path/to/checkout` from this directory. It checks 37 distinct Octopus cutoffs on eleven trees against the study's floating-point CDF. In the study checkout run `sage --preparse costs.sage` followed by `sage -python /absolute/path/to/study/check_sage_witness.py`. The latter prints the outcome of the original chain-length helper, then checks all six profiles with the indicated length supplied.
