# Standalone PORS calibrated-gas exclusion

The selected theorem PorsGas.lower proves lower bounds of **135,191 calibrated gas at 65,536 queries** and **153,920 at 1,048,576 queries** for the PORS+FP family under the 10,000,000 expected signing-hash cap. Its assumptions permit every full word, positive WOTS length and layer count, every attainable WOTS digit sum, and every source Octopus chooser output. The true clipped binomial mixture must be at most 2^-128. These bounds help establish the overall FORS/PORS calibrated optima. The higher, exact PORS-only minima of 174,111 and 184,724 come from the separate exhaustive scanner.

## Verified artifacts

The standalone bundle is `gas.json`, SHA-256 `8bc70f3cfa5bb33089b94b5af91b967154c10656ff0a85a1f377f34c4d03dfbe`. The complete verification record is `gas-evidence.json`. The bundle has no declared prior-artifact dependencies. The 29,978-byte Lean source selects a single theorem whose canonical statement is 17,254 bytes. The isolated pinned protocol verifier passed leanchecker, leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron. Lean is pinned to 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Mathematical reduction

Write V for the true verification hash count, B for signature bytes, and m for the authentication-node threshold. The theorem proves a lower bound on the integer expression **16B + 36117 + 194(V + m + 5a + 26)**. Every source calibrated score dominates this expression because ceil(log2(k 2^a)) ≥ a, the contract uses the larger coefficients 36117.58115183245 and 194.2041884816754, and gas is rounded to the nearest integer before taking the calldata maximum. The verification cap can be imposed afterward. The theorem uses the necessary chooser inequality m ≥ max(0,(k−1)a−22), so the exact PMF and stop rule are unnecessary for this exclusion.

Let v = (w−1)l−S be the WOTS deficit. An injection into multisets bounds the true number of accepted words by choose(l+v−1,l−1), hence by 2^(l+v−1). The signing cap allows at most 10,000,000 expected WOTS draws. Full capacity w^l ≥ 2^128 therefore forces l+v ≥ 106, so 256l+194v ≥ 20,564. Full capacity also forces lw ≥ 128, implying the signer cannot afford a subtree height u ≥ 17. The PORS leaf costs force a ≤ 22.

Substituting into the exact byte and verification identities gives the monotone cost floor

    41867 + 21016 ceil(h/16) + 450(h+k) + 644 max(0,(k−1)a−22) + 970a.

The kernel verifies that every positive integer triple with cost below the specified bound and a ≤ 22 lies below one of 18 covering triples at the smaller query budget or 22 at the larger one. For each covering endpoint, explicit downward-rounded binomial weights or a second-moment tail bound prove that the true clipped risk strictly exceeds 2^-128. The theorem proves that the risk is nonincreasing in each of h, k and a, transferring that strict exclusion to every covered triple. The external corner generator determines which finite inequalities to try. Kernel-checked coverage and exact arithmetic establish their sufficiency.
