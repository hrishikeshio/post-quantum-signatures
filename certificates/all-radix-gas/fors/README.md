# Exhaustive FORS+C verification-gas minima

These calculations use 16-byte hashes, all-nonzero transaction data, the study's effective `k−1`-tree binomial predicate and a limit of 10,000,000 expected signing hashes. All integer radices `w≥2`, WOTS+C lengths `l≥1` with `w^l≥2^128`, attainable digit sums, and positive heights and layer counts with `d|h` are included. The search allows unlimited verifier hashes. Every minimizing witness uses fewer than 450, so the same values hold when the 450-hash limit applies. The result certifies the study model. It does not establish a cryptographic security reduction.

| Layers | Queries | Grinding | Bytes | Verifier hashes H | Calibrated gas | Signing hashes | (h,d,k,a,z,w,l,S) |
|---|---:|---|---:|---:|---:|---:|---|
| d≥1 | 65,536 | z=a | 3,364 | 232 | 135,191 | 9,741,510 | (14,1,9,17,17,6,50,180) |
| d≥1 | 65,536 | z≥a | 3,348 | 230 | 134,547 | 9,813,885 | (13,1,9,17,20,6,50,181) |
| d≥1 | 1,048,576 | z=a | 3,848 | 286 | 153,920 | 9,564,751 | (24,2,7,18,18,6,50,179) |
| d≥1 | 1,048,576 | z≥a | 3,720 | 298 | 153,705 | 9,455,908 | (26,2,8,15,19,7,46,199) |

At 65,536 queries, requiring at least two layers raises these gas minima to 151,360 for z=a and 149,821 for z≥a. Both higher-budget minima are already attained by two-layer signatures. The JSON reports give every table witness and its calibration operation count.

## Gas conventions

For Pinned Sage FORS+C, `ops=H+1`. With size B bytes, total verification gas equals `max(40B,16B+round(36117.58115183245+194.2041884816754*ops))`. Gas excludes the 21,000 transaction base. The raw verifier routine counts two fixed hashes alongside the hypertree and FORS authentication work. The calibration's FORS core has three fixed operations. `gas.py` evaluates the decimals as exact integers and rounds ties to even. The program also optimizes the convention that puts H directly in the regression, and repeats both optimizations with the displayed shorter coefficients 36117.58 and 194.204. [Pinned cost and gas functions](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L702-L734)

| Layers | Queries | Grinding | Full coefficients, H+1 | Short coefficients, H+1 | Full coefficients, H | Short coefficients, H |
|---|---:|---|---:|---:|---:|---:|
| d≥1 | 65,536 | z=a | 135,191 | 135,191 | 134,997 | 134,997 |
| d≥1 | 65,536 | z≥a | 134,547 | 134,547 | 134,353 | 134,352 |
| d≥2 | 65,536 | z=a | 151,360 | 151,360 | 151,321 | 151,321 |
| d≥2 | 65,536 | z≥a | 149,821 | 149,820 | 149,626 | 149,626 |
| d≥1 or d≥2 | 1,048,576 | z=a | 153,920 | 153,920 | 153,899 | 153,899 |
| d≥1 or d≥2 | 1,048,576 | z≥a | 153,705 | 153,705 | 153,510 | 153,510 |

At the higher query budget with z=a, the raw-H objective selects a different witness. Its tuple is (24,2,7,18,18,7,46,198), with 3,720 bytes, 300 verifier hashes and 9,582,537 signing hashes.

## Reproduction

Copy `gas.py` and `audit_fors.py` into one directory and run Python 3.12 or newer with assertions enabled.

```sh
python gas.py 16 --ceiling 136500 --output q16.json
python gas.py 20 --ceiling 155500 --output q20.json
python gas.py 16 --min-layers 2 --ceiling 163000 --output q16-hypertree.json
python gas.py 20 --min-layers 2 --ceiling 155500 --output q20-hypertree.json
```

The gas ceilings seed the finite search. A reported feasible result below its ceiling also excludes any unseen winner above it. Each run rechecks the attaining tuples. The four JSON files retain the exact input ceilings, counting statistics, witnesses and totals under all eight grinding and calibration combinations. In their keys, `free` permits z≥a, `fixed` enforces z=a, `study` uses H+1, `simplified` uses H, and `short` uses displayed coefficients. [Source of the shared exact FORS routines](https://github.com/hrishikeshio/post-quantum-signatures/tree/research/certificates/all-radix-floor/fors)

## Why the exclusions cover all choices

For ceiling G, all-nonzero calldata gives B≤⌊G/40⌋. The shortest possible layer costs 36 bytes, hence d≤⌊(B−32)/36⌋. Signing alone gives u=h/d≤22 and a≤z≤22. For fixed d,u,k,a, let F=(k−1)(a+1). The size is 32+4d+16(F+h+dl), giving the upper bounds on k and l. The smallest integer radix for length l is found by exact binary search in w^l≥2^128. An uncapped composition count C(v+l−1,l−1) bounds the number of valid words at any deficit e≤v. The verifier computes H=2+h+F+d(e+2). Inverting the lower of the four monotone gas curves at the least possible size gives a conservative v. These bounds prune lengths and configurations that already exceed the signing budget.

For each remaining h,k,a, the exact binomial expectation before forced-zero grinding is E[(1−(1−2^−a)^R)^(k−1)] for R distributed as Bin(q,2^−h). The shared routines first use a downward-rounded partial binomial sum. The surviving cases use the alternating binomial expansion, together with outward-rounded 512-bit interval exponentiation. Assertions require a strict separation at the necessary neighboring thresholds. The smallest secure z minimizes signing work. It gives every solution available at any larger z. A fixed-z solution exists only when this minimum is a.

For each remaining length and radix, deduct the fixed FORS work (k−1)(3·2^a−1)+1, the 2·2^z grinding hashes, and d[2^u(lw+2)−1] hypertree hashes. The remaining signer budget bounds the WOTS attempts per layer. As w increases, w^l grows and the remaining budget decreases. A failed bound using the uncapped composition count therefore excludes every larger radix. For each surviving radix, compute the first deficit e whose exact bounded-digit coefficient ν reaches the required count. Every smaller deficit that fails the uncapped composition bound can be skipped by binary search. The remaining deficits are visited in order. The first successful one yields the smallest H and simultaneously the smallest gas at that radix and length. No monotonicity of the exact digit coefficient is assumed.

## Lean proof of the four calibrated lower bounds

`ForsFloor.lean` proves `ForsGas.lower` for the four all-depth values in the first table. It uses the actual cardinality of fixed-sum radix words for signer work and the rational binomial expectation for security. The proof excludes every smaller gas value without assuming a verifier-hash ceiling. For each cost threshold, a finite comparison covers the entire natural-parameter space by insecure regions and residual signing cases. The extended model has 32 and 54 insecure region endpoints, with 4 and 14 residual signing rows. The fixed model has 35 and 55 endpoints, with 2 and 4 residual rows. A residual row constrains the WOTS length, minimum radix and maximum deficit. Unbounded composition counts and exact fixed-sum coefficients rule out every radix and target sum in those rows.

On Linux, the following command replays the serialized theorem through the six pinned kernels using Docker with the `open-math-full-lean` image. The verifier checkout must be at `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`. The script checks this revision, enforces the 1,100-second time limit, and compares the exported declaration closure and axioms with the pinned Lean and Mathlib baseline. It sets one worker for con-leche’s verified declaration fold to limit memory use. The report records the worker count and content hashes for the source, proof export and baseline. [Pinned verifier](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7)

```sh
python3 verify_floor.py /path/to/pnp.fun --source ForsFloor.lean --output ForsFloor-evidence.json
```

## Prior work

PASdeco reported 136,356 and 155,364 under z=a with additional target-layer and independent grinding restrictions, including ν≥2^112 and at most 2^18 WOTS attempts. With only the track's aggregate signer budget, the respective calibrated witnesses use 1,385,678 and 923,947 WOTS attempts. Their valid layers have 109 and 110 bits of cardinality. The prior report remains informative for its own restricted search. The two exact full-word byte minima in PR 137 optimize another objective. [PR 135](https://github.com/MuncleUscles/post-quantum-signatures/pull/135) · [PR 137](https://github.com/MuncleUscles/post-quantum-signatures/pull/137)
