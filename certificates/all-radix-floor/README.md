# Signature-size floors under the SPHINCS− study model

**Hrishikesh Huilgolkar (@hrishikeshio)**

Under a cap of 10,000,000 expected signing hashes and 450 verification hashes, the smallest full-word signatures across FORS+C and PORS+FP are **2,792 bytes at 65,536 signing queries** and **3,000 bytes at 1,048,576 queries**. Both are two-layer PORS+FP signatures. An exhaustive integer calculation proves the lower bounds across all integer radices, positive layer counts dividing the height, positive chain lengths with 128-bit capacity, and attainable WOTS+C target sums. The proof and checker for each family are in [pors](pors/RESULTS.md) and [fors](fors/RESULTS.md).

| Signature family | Queries | Bytes | Layers | Radix | Chains | Target sum | Signing hashes | Verification hashes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| PORS+FP | 65,536 | 2,792 | 2 | 24 | 28 | 480 | 9,698,479 | 449 |
| PORS+FP | 1,048,576 | 3,000 | 2 | 22 | 29 | 450 | 9,903,881 | 450 |
| FORS+C, z=a | 65,536 | 3,092 | 1 | 35 | 25 | 632 | 9,952,752 | 388 |
| FORS+C, z=a | 1,048,576 | 3,272 | 2 | 16 | 32 | 344 | 9,946,701 | 416 |

The PORS witnesses use (height, k, a, Octopus cutoff) = (24, 9, 13, 83) and (24, 8, 16, 95). In FORS+C, restricting to two or more layers raises the first floor to 3,144 bytes. Allowing z≥a with two hash calls per grinding attempt gives FORS+C floors of 3,044 and 3,256 bytes.

## Reproduce the exhaustive calculation

Run `python3 verify.py` here with Python 3.12 or newer and normal assertions enabled. The calculations use the standard library. They bound the search using the cost and capacity inequalities, check the two attaining PORS tuples against the full clipped risk, and count every feasible strict improvement. The FORS audit uses outward-rounded probability intervals. The PORS audit uses downward-rounded positive terms for exclusions and integer Octopus subtree counts for the final candidates. No numerical tolerance decides an inequality.

The article rounds the chain count up so a radix-w word can contain the whole digest. The primary calculation permits any positive l with w^l ≥ 2^128. Each minimum is attained at the article's ceiling length. The pinned Sage source instead expresses the chain count using floor division and Sage 10.6 raises a TypeError at radices 22 and 24. Interpreting its floor formula mathematically gives 2,760 and 2,936 bytes across the two families. Those two encodings have capacity below 128 bits. The costs at all four PORS witnesses reproduce with the pinned Sage routines after supplying the respective integer chain lengths. [Article, §3.5](https://ethresear.ch/t/sphincs-minus-efficient-stateless-post-quantum-signature-verification-on-the-evm/25165) · [Pinned cost model](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage)

## What the six kernels verify

| Bundle in `lean/` | Selected theorem | Scope |
|---|---|---|
| `single.json` | `PorsSingle.result` | All full-word single-tree PORS+FP signatures at 1,048,576 queries require at least 3,000 bytes, even with unlimited verifier work. Uses the full clipped binomial predicate. |
| `radix.json` | `PorsRadix.result` | Every PORS candidate of at most 3,096 bytes falls in one of four finite layer/radix bands. All full-word radices above 113 and all layer counts above four are excluded. |
| `witness.json` | `RadixWitness.result` | The two PORS witnesses satisfy their exact risk inequalities and their cost identities at the given Octopus thresholds and favorable subset counts. The risk proof imports the exact credited artifact from PR 134. |
| `lower.json` | `PorsLower.result` | A strict lower bound from downward-rounded partial binomial sums excludes a parameter set for the full clipped risk. |

Each bundle has a matching six-kernel report in `lean/reports/`. Run `bash lean/recheck.sh PROTOCOL_CHECKOUT TRACK_MAIN_CHECKOUT RESEARCH_CHECKOUT` with the pinned verifier Docker image available. The exhaustive exclusion across both families, the Octopus chooser and its subtree counts remain computational parts of the proof. The selected theorem in the upstream submission is the first row.

## Model and prior results

The scope is the study's classical occupancy predicates, the study's uniform independent WOTS radix-digit model, and the specified expected hash costs. A concrete arbitrary-radix digest encoding must justify that sampling model separately. A FORS+C signature with one omitted tree fixes its a-bit index, hence z≥a. The degenerate case k=1 leaves zero message-dependent trees and risk 2^(-z); the signer cap forces z≤22 and excludes this case immediately. Calibrated gas optimization, implementation measurements, and a full security reduction are outside the result. [Security model](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage) · [FORS+C deployment analysis](https://github.com/nconsigny/SPHINCs-/blob/main/SECURITY-ANALYSIS.md)

The PORS geometries and risk certificates come from Hrishikesh Huilgolkar's earlier PR 134. TheBarLab reported the 3,272-byte FORS+C row, je26 compared FORS+C floors on twelve radices, and PASdeco reported a 3,092-byte single-tree candidate at radix 36. The improvements here are the smaller PORS witnesses, the exhaustive exclusion of smaller signatures, and the formal bounds listed above. [PR 134](https://github.com/MuncleUscles/post-quantum-signatures/pull/134) · [PR 128](https://github.com/MuncleUscles/post-quantum-signatures/pull/128) · [PR 131](https://github.com/MuncleUscles/post-quantum-signatures/pull/131) · [PR 135](https://github.com/MuncleUscles/post-quantum-signatures/pull/135)

To repeat the source cross-checks, check out EVM-SPHINCs-Parameters at `00d4244949b27dd5e419d988037f55918b8aa7a6`. Run `python3 study/check_octopus.py /path/to/checkout` from this directory. It checks 21 distinct Octopus cutoffs on six trees against the study's floating-point CDF. In the study checkout run `sage --preparse costs.sage` followed by `sage -python /absolute/path/to/study/check_sage_witness.py`. The latter prints the outcome of the original chain-length helper, then checks all four profiles with the indicated length supplied.
