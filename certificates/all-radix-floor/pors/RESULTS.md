# PORS+FP minima across integer radices

For a 128-bit word, the integer search gives **2,792 bytes at 65,536 signing queries** and **3,000 bytes at 1,048,576 queries** under the study's 10,000,000 expected signing hashes and 450 verifier hashes. Every integer radix of at least two, all positive chain counts satisfying `w^l ≥ 2^128`, all target sums with at least one encoding, all positive `k,a`, and all positive layer counts `d` dividing `h` are covered. Both witnesses also have the minimum possible length `ceil(log_w(2^128))` at their chosen radix. The claim concerns the stated PORS risk calculation, uniform independent WOTS digits, and the study's Octopus threshold chooser. An implementation using non-power-of-two digits also needs an encoding and sampling rule consistent with those assumptions.

| Chain-length convention | log₂ q | Bytes | h | d | k | a | w | l | Target S | Octopus m | Sign hashes | Verify hashes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Full 128-bit word | 16 | **2,792** | 24 | 2 | 9 | 13 | 24 | 28 | 480 | 83 | 9,698,479 | 449 |
| Full 128-bit word | 20 | **3,000** | 24 | 2 | 8 | 16 | 22 | 29 | 450 | 95 | 9,903,881 | 450 |
| Floor formula | 16 | **2,760** | 24 | 2 | 9 | 13 | 24 | 27 | 466 | 83 | 9,675,993 | 431 |
| Floor formula | 20 | **2,936** | 24 | 2 | 8 | 16 | 24 | 27 | 463 | 95 | 9,981,219 | 448 |
| Free positive chain count | 16 | **1,848** | 36 | 2 | 9 | 11 | 10 | 1 | 9 | 66 | 6,918,305 | 116 |
| Free positive chain count | 20 | **1,912** | 40 | 2 | 9 | 11 | 2 | 1 | 1 | 66 | 9,015,441 | 120 |

The floor rows implement the exact integer extension `w^l ≤ 2^128 < w^(l+1)` of the source expression. Both witnesses use fewer than 128 bits of word capacity. Sage 10.6 raises a type error on symbolic floor division for these arbitrary radices. The cost expressions still admit an integer evaluation after specifying the chain length. In the third convention a single base-10 or base-2 digit suffices, and the target sum admits exactly one word. Those rows diagnose the effect of omitting the digest-coverage requirement. The costs and risks throughout describe the study model. A cryptographic reduction for these encodings remains an open question. [Pinned cost equations](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage) · [Pinned security equations](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage)

## Certifying the witnesses

Let H = 2ʰ, t = k2ᵃ and R have the binomial distribution with q trials of probability 1/H. The relevant risk is E[C(min(kR,t),k)]/C(t,k). Removing the clipping gives an upper bound. The number Aⱼ of k-subsets meeting each of j labelled blocks of k items equals Σᵢ(−1)ʲ⁻ⁱ C(j,i)C(ki,k). Choosing which blocks are occupied gives C(kR,k) = ΣⱼC(R,j)Aⱼ. Consequently it is enough to compare 2¹²⁸ ΣⱼAⱼC(q,j)Hᵏ⁻ʲ ≤ C(t,k)Hᵏ. All six witnesses satisfy this integer inequality.

For the Octopus work, count k-subsets of the left-filled binary tree by authentication size. Split at the root. For i selected leaves on the left and k−i on the right, multiply child counts, add their authentication sizes, and add one sibling exactly when only one child is occupied. Dividing C(t,k) by the cumulative favorable count and rounding up gives the integer PORS search work A(m). Substituting A(m) and the exact digit-sum coefficient into the twenty chooser steps verifies each witness.

## Excluding every smaller candidate

Let B be a witness's byte count, u=h/d, and M=⌊(B−33−4d)/16⌋−h−dl−k. A smaller signature requires `m≤M`. The chooser starts at (k−1)a−22 and increases by at most 19, providing an immediate lower bound on m. The signer's fixed cost is d[2ᵘ(lw+2)−1]+3k2ᵃ−1. It bounds both u and a below 23. The byte count bounds k, d and l. For fixed l, the least possible radix is found by an integer root test in the relevant convention.

For a lower bound on forgery risk, couple a smaller number q′=min(q,128H) of queries to q. At q′, bound (1−1/H)^q′ by squaring with downward rounding at 640 fractional bits. Propagate the binomial masses with the recurrence P(r)=P(r−1)(q′−r+1)/[(H−1)r], always rounding down. Even a partial sum of those lower bounds can exclude a tuple. For crowded instances with q/H≥1, the second-moment inequality gives P(R≥q/(2H))≥1/8. A strict failure at a given h excludes every smaller h by monotonicity. No floating-point approximation can exclude a tuple in this computation.

For deficit D=(w−1)l−S, the target count is at most C(D+l−1,l−1), and the verifier bounds D. For each surviving shape, A(M) is a lower bound on PORS attempts. Conditioning on the other l−1 digits gives a lower bound of w on WOTS attempts. Let N=d2ᵘ and U=10,000,000−(3t−1)−2A(M). Then even the largest affordable hypertree gas is at most 42U+[g(l)−42]N, where g(l)=30+6⌈(28+16l)/32⌉. When M is below the forced final return, the chooser must satisfy 100P−111F < 11G, where P is PORS gas, F is the reference FORS+C gas, and G is hypertree gas. Evaluate P with A(M) and G at its upper bound to exclude every radix and target sum in the shape at once.

| Model | log₂ q | Shapes surviving initial bounds | Ruled out by signing | Ruled out by chooser | Remaining |
|---|---:|---:|---:|---:|---|
| Full | 16 | 8 | 7 | 1 | 0 |
| Full | 20 | 7 | 5 | 1 | One shape has no affordable radix |
| Floor | 16 | 11 | 8 | 2 | One shape permits just radix 27 |
| Floor | 20 | 5 | 4 | 1 | 0 |
| Free | 16 | 70 | 68 | 2 | 0 |
| Free | 20 | 50 | 47 | 3 | 0 |

In the full-word q=2²⁰ residual shape `(h,d,k,a,l)=(24,2,8,16,28)`, the smallest radix is 24. Even the relaxed upper bound on valid target words is too small for the signer's remaining budget. In the floor-formula q=2¹⁶ residual shape `(24,2,9,13,26)`, enumerate the permissible deficits at radix 27. The largest target-word count across deficits 0 through 165 still forces **at least 10,990,199 signing hashes**, even allowing the cheaper authentication work at m=84. Both residual shapes are excluded.

Run `python audit.py` from this directory to check every witness and strict lower bound. The script uses only Python's standard library. Add `--verbose` to print the individual residuals. The Python computation checks the universal exclusions by integer enumeration. Separate Lean artifacts establish the particular statements identified in the repository README.

## Attribution

Nicolas Consigny's EVM study adapted Blockstream Research's SPHINCS parameter-search toolbox. Its Octopus probability routine credits MehdiAbri's PORS+FP implementation. This certificate independently counts leaf subsets in a left-filled tree to reproduce the authentication probabilities, and retains the study's prescribed threshold chooser. [Pinned EVM study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6) · [Blockstream Research toolbox](https://github.com/BlockstreamResearch/SPHINCS-Parameters) · [PORS+FP implementation](https://github.com/MehdiAbri/PORS-FP)

Hrishikesh Huilgolkar previously contributed two radix-16 PORS+FP witnesses at 2,920 and 3,096 bytes. The full-word witnesses here use integer radices 24 and 22. [PORS+FP witness contribution, PR 134](https://github.com/MuncleUscles/post-quantum-signatures/pull/134)

## Exact single-tree audit

At d=1 the PORS+FP minima are 2,980 and 3,764 bytes under both caps, with the full parameters in the main README. At the larger budget a candidate with h=12, k=13 and a=17 survives the first security bounds. To exclude it, put T=2^a+1 and u=32. The clipped and unclipped expectations can differ only when R≥T. On that event the normalized forgery term lost to clipping is at most C(kq,k)/C(k2^a,k). Moreover C(R,u)≥C(T,u), so the probability of this event is at most C(q,u)/(2^(hu) C(T,u)). Subtracting the product of these two upper bounds from the exact unclipped factorial-moment expectation still gives a risk strictly above 2^-128. This resolves the residual geometry. The single-tree FORS+C search also excludes every smaller signature in the z≥a model.
