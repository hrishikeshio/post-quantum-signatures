# PORS+FP gas minima under the two hash caps

The search permits every integer radix w ≥ 2, every positive length l with w^l ≥ 2^128, every attainable WOTS digit sum and every positive layer count d. It also reports minima for d ≥ 2. Every winner uses the smallest full-capacity length for its radix. The caps are 10,000,000 expected signing hashes and 450 verification hashes. Gas assumes nonzero calldata and excludes the shared 21,000 transaction base charge.

| Queries | Layers | Track headline gas | Calibrated study gas |
|---:|:---|---:|---:|
| 65,536 | At least one | 127,520 | 174,111 |
| 65,536 | At least two | 141,964 | 178,589 |
| 1,048,576 | At least one | 147,693 | 184,724 |
| 1,048,576 | At least two | 147,693 | 184,724 |

The headline takes the larger of 40B and 16B + round(36117.58 + 194.204H), where B counts signature bytes and H counts verification hashes. Rounding uses ties to even. The pinned estimate_contract_verify_gas function counts H + m + 5 ceil(log2(k 2^a)) + 26 operations and uses the full coefficients 36117.58115183245 and 194.2041884816754. Applying the full coefficients to H alone gives the same minima as the headline. The saved results list all witnesses and both sides of the maximum.

## Replay

Run `python3 min_gas.py --output reproduced.json` and compare the file with `results.json`. The checker loads the adjoining all-radix-floor/pors/audit.py after verifying its SHA-256. Set PORS_AUDIT_SOURCE to its path when using a different directory layout. [Pinned audit module](https://github.com/hrishikeshio/post-quantum-signatures/blob/4e894ef38adfdb5223bcca7638ea82db4576c726/certificates/all-radix-floor/pors/audit.py)

For the independent witness check, run `sage --preparse costs.sage` in the pinned upstream study directory, followed by `sage -python /path/to/check_sage_witnesses.py /path/to/results.json`. The check supplies each indicated full-word length to the original signing, verification, size and contract-calibration routines. It uses the study's Octopus PMF, threshold selection and gas arithmetic. The calibrated all-layer winners coincide with the earlier C and D witness profiles. [Pinned upstream study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6)

## Finite search

For a strictly better gas value g, B ≤ floor(g/40). The size formula B = 32 + 4d + 16(h + dl + k + m) bounds k, d and l. The signing cap bounds a ≤ 22 and the subtree height u = h/d ≤ 21. The source selector starts at m = (k−1)a−22, checks up to twenty thresholds and forces the last when necessary. A start below the smallest possible authentication size makes the first upstream PMF lookup undefined. For each k and a, the existing audit obtains a lower bound on h by monotonicity of the exact clipped risk. Downward-rounded binomial masses and the half-mean second-moment inequality eliminate candidates whose risk strictly exceeds the target.

For each remaining h, d, k, a and l, compute the smallest full-capacity radix W. The byte and gas limits bound m. The verification and execution limits bound the remaining WOTS chain steps D = (w−1)l−S. The target-sum word count is at most choose(D+l−1,l−1). Specifying all but one digit determines the last one, so WOTS needs at least w expected draws. These inequalities and fixed tree work bound w from above.

The greatest permitted threshold gives a lower bound on expected Octopus draws. Combining it with fixed signing work eliminates candidates and bounds the remaining WOTS work. A threshold below the forced twentieth return must pass the study's strict gas ratio. The signing cap bounds the available hypertree work, which can exclude further thresholds. The checker evaluates the remaining radices and target sums individually. Reflecting a chain deficit above the midpoint preserves the accepted word count, Octopus threshold, size and signing work, and reduces verification cost. Searching the lower half therefore suffices for a strict improvement.

The search uses integer ceilings, exact combinatorial counts and the first accepting threshold. Each winning security inequality has an exact rational upper bound from the unclipped occupancy numerator. Clipping can only decrease this numerator. The checker raises an error on an unresolved comparison. The result concerns the study's classical risk predicate and uniform independent radix-word grinding model.
