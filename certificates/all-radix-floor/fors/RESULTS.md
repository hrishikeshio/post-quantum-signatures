# FORS+C under the 450-hash verification and 10,000,000-hash expected signing caps

Run `python ../verify.py` from this directory to check the published tables, or `python audit_fors.py` to print the search results. Both use the Python standard library. Each witness lists (bytes, h, d, k, a, z, w, l, S, signing hashes, verification hashes). Integer interval arithmetic certifies the study's binomial predicate. The finite exclusion is a reproducible computational proof, outside the six proof kernels.

| WOTS convention | q | z | All d >= 1 | d >= 2 |
|---|---:|---|---:|---:|
| Full word or ceiling | 65,536 | a | 3,092 | 3,144 |
| Full word or ceiling | 65,536 | >= a | 3,044 | 3,080 |
| Floor formula | 65,536 | a | 3,060 | 3,080 |
| Floor formula | 65,536 | >= a | 3,028 | 3,048 |
| Full word or ceiling | 1,048,576 | a | 3,272 | 3,272 |
| Full word or ceiling | 1,048,576 | >= a | 3,256 | 3,256 |
| Floor formula | 1,048,576 | a | 3,208 | 3,208 |
| Floor formula | 1,048,576 | >= a | 3,192 | 3,192 |

A full 128-bit word requires w^l >= 2^128. The ceiling adds w^(l-1) < 2^128. The pinned Sage floor-log rule, interpreted mathematically, means w^l <= 2^128 < w^(l+1), with l positive. The pinned FORS+C signer sets z=a. The extended model enforces z bits including the omitted a-bit index, scales the conditional forgery term by 2^-z, and charges two hash calls on each of 2^z expected grinding attempts. Both use the FORS+C effective k−1 tree predicate from the deployment analysis. The separate generic FORS routine uses k trees. [Deployment security analysis](https://github.com/nconsigny/SPHINCs-/blob/213a5539ddffb3d1678d15ac9fed3e0299237931/docs/SECURITY-ANALYSIS.md)

## Finite exclusion

Put u=h/d >= 1, F=(k-1)(a+1) and e=(w-1)l-S. Any candidate smaller than B bytes satisfies the three bounds below.

    32 + 4d + 16(F+h+dl) < B
    2+h+F+d(e+2) <= 450
    d[2^u(lw+2)-1] + (k-1)(3*2^a-1)+1 + 2*2^z + d ceil(w^l / nu(e)) <= 10,000,000.

The symmetry of the digit-sum polynomial shows nu(e)=nu(S), where nu(e) is the coefficient of x^e in (1+x+...+x^(w-1))^l. Dropping digit upper bounds gives nu(e) <= C(e+l-1,l-1). The byte inequality gives d <= (B-33)/36, bounds k by using a>=1, and bounds l after subtracting F and h. The signing inequality gives u<=22 and a<=z<=22. For each admissible l, binary search finds its least integer radix. Even giving that radix 450 deficit and 10,000,000 permitted attempts excludes l if its word count exceeds 10,000,000 C(450+l-1,l-1). The minimum of lw and of w^l across these remaining lengths are lower bounds on every admissible tree cost and word count respectively.

For each d,u,k,a, use these bounds, the byte bound on l and the verifier bound e<=v to prune. For each remaining l the radix loop starts at its least possible w. It stops when the increasing w^l exceeds the decreasing available per-layer attempts times C(v+l-1,l-1), or when the fixed signer cost exceeds its cap. Every still possible e is checked by exact inclusion-exclusion for nu(e). Once one feasible e is found the other targets have identical byte cost. The smallest secure z leaves the largest WOTS signer budget.

For all security decisions, R~Bin(q,1/H), H=2^h, A=2^a. Before the forced-zero factor, the exact expectation is

    sum_{j=0}^{k-1} (-1)^j C(k-1,j) [1 - (1-(1-1/A)^j)/H]^q.

This follows by expanding [1-(1-1/A)^R]^(k-1) and applying the binomial probability generating function. The code bounds each rational base in 512-bit fixed point, exponentiates with outward-rounded multiplications, and reverses endpoints on negative terms. Assertions require an interval small enough to separate every relevant threshold. A faster preliminary lower bound only rejects candidates. It replaces q by min(q,64H), allowed by monotonicity of the expectation in q, and sums downward-rounded positive binomial masses for r=1,...,min(q,384), obtaining masses from p0 by the adjacent-binomial recurrence. The verification script prints an exact integer witness for each table entry.

## Attribution

Nicolas Consigny's EVM parameter study adapted Blockstream Research's SPHINCS parameter-search toolbox. Their signing and verification equations, target-sum construction, and reference parameters define this comparison. [Pinned EVM study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6) · [Blockstream Research toolbox](https://github.com/BlockstreamResearch/SPHINCS-Parameters)

TheBarLab reported the 3,272-byte q = 2²⁰ point at (h,d,k,a,z,w,l,S) = (24,2,7,18,18,16,32,344) in a power-of-two radix search. At q = 2¹⁶, je26 reported 3,144 bytes for d ≥ 2 and 3,108 bytes for d ≥ 1 in a twelve-radix search. PASdeco subsequently reported the 3,092-byte single-tree minimum in a gas-frontier audit with (h,d,k,a,z,w,l,S) = (13,1,10,16,16,36,25,629). Our independent all-integer exclusion reproduces that size and supplies an alternative radix-35 witness. The 3,092-byte value was previously reported by PASdeco. [TheBarLab, PR 128](https://github.com/MuncleUscles/post-quantum-signatures/pull/128) · [je26, PR 131](https://github.com/MuncleUscles/post-quantum-signatures/pull/131) · [PASdeco, PR 135](https://github.com/MuncleUscles/post-quantum-signatures/pull/135)
