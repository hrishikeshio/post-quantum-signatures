# PORS+FP gas minima under the two hash caps

The scanner permits every integer radix (w≥2), every positive word length (l) with (w^l≥2^{128}), every attainable digit sum and every layer count (d≥1). It also repeats the search with (d≥2). Each reported winner uses the smallest full-capacity length for its radix. The caps are 10,000,000 expected signing hashes and 450 verification hashes. The gas model assumes nonzero calldata and excludes the common transaction base charge of 21,000.

| Queries | Layers | Track headline | Calibrated study |
|---:|:---|---:|---:|
| 65,536 | At least one | 127,520 | 174,111 |
| 65,536 | At least two | 141,964 | 178,589 |
| 1,048,576 | At least one | 147,693 | 184,724 |
| 1,048,576 | At least two | 147,693 | 184,724 |

The headline uses (G=max(40B,16B+mathrm{round}(36117.58+194.204H))), where (B) counts signature bytes and (H) counts verification hashes. Rounding uses ties to even. The pinned `estimate_contract_verify_gas` uses (H+m+5lceillog_2(k2^a)ceil+26) operations and the full coefficients 36117.58115183245 and 194.2041884816754. Applying the full coefficients to (H) without the other operations gives the same minima as the headline. The saved results list all witnesses and both sides of the calldata maximum.

## Replay

Run `python3 min_gas.py --output reproduced.json` and compare `reproduced.json` with `results.json`. The checker imports the adjoining `all-radix-floor/pors/audit.py` and verifies its SHA-256 before loading it. Set `PORS_AUDIT_SOURCE` to the path of that same file if using another directory layout. [Pinned audit module](https://github.com/hrishikeshio/post-quantum-signatures/blob/4e894ef38adfdb5223bcca7638ea82db4576c726/certificates/all-radix-floor/pors/audit.py)

For the independent witness check, run `sage --preparse costs.sage` in the pinned upstream study directory, followed by `sage -python /path/to/check_sage_witnesses.py /path/to/results.json`. The check supplies each indicated full-word length to the original signing, verification, size and contract-calibration routines. It preserves the study's Octopus PMF, threshold selection and gas arithmetic. The calibrated all-layer winners coincide with the earlier C and D witness profiles. [Pinned upstream study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6)

## Why the finite enumeration is sufficient

For a strictly better gas value (g), (B≤lfloor g/40floor). The size formula (B=32+4d+16(h+dl+k+m)) bounds (k,d,l). The signing cap bounds (a≤22) and the subtree height (u=h/d≤21). A supported Octopus selector starts at (m_0=(k-1)a-22), checks up to twenty thresholds and forces the last when necessary. A start below the smallest possible authentication size makes the first upstream PMF lookup undefined. For each (k,a), the existing audit obtains a lower bound on (h) using monotonicity of the exact clipped risk. Downward-rounded binomial masses and the half-mean second-moment inequality only eliminate candidates with a strictly excessive risk.

For each remaining (h,d,k,a,l), compute the smallest full-capacity radix (W). Both byte and gas limits bound (m), and the verification and execution limits bound the remaining WOTS chain steps (D=(w-1)l-S). The number of target-sum words is at most (inom{D+l-1}{l-1}). Specifying all but one digit determines the last one, so the expected number of WOTS draws is at least (w). These two inequalities and the fixed tree work impose an upper bound on (w); larger (w) only raises the required word space and fixed signing work.

The largest allowed threshold gives the smallest number of Octopus draws. Combining this lower bound with the fixed signing cost eliminates candidates and bounds the remaining WOTS work. A candidate selector threshold below the forced twentieth return must pass the study's strict gas ratio. The signer cap bounds the available hypertree work from above, permitting further thresholds to be excluded. The remaining radices and digit sums are checked individually. Replacing a deficit above the midpoint by its complementary deficit preserves the accepted word count, Octopus threshold, signature size and signing work, and reduces the verification cost. It therefore suffices to search the lower half for a strict improvement.

The finite search evaluates exact integer divisions, combinatorial counts, and the first accepting threshold. Each attaining risk also passes an exact rational upper bound obtained by expanding the non-clipped occupancy numerator; clipping can only decrease it. The checker fails explicitly on an unresolved risk comparison. The scope is the study's classical risk predicate and uniform independent radix-word grinding model.
