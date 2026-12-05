# Single-tree Regime B signature-size minima

**Hrishikesh Huilgolkar (@hrishikeshio)**

`SignerOneBytes.minima` states an `IsLeast` result across full-word FORS+C and PORS+FP signatures with exactly one hypertree layer and at most 10,000,000 expected signing hashes. Its admissible set uses the same two predicates for the attaining witnesses and the universal lower bound. [Standalone Lean source](SignerOneBytes.lean)

| Signing queries | Before, with the 450-hash verifier cap | Regime B, signer cap only | Attaining PORS tuple `(h,d,k,a,w,l,S,m)` | Expected signer hashes | Raw verifier hashes | Source gas |
|---:|---:|---:|---|---:|---:|---:|
| 65,536 | 2,980 B | **2,932 B** | `(12,1,11,16,85,20,1243,138)` | 9,994,974 | 601 | 251,016 |
| 1,048,576 | 3,764 B | **3,764 B** | `(14,1,13,16,12,36,281,170)` | 9,967,629 | 315 | 215,000 |

The baseline keeps the signer cap and raw verifier cap. The 48-byte improvement at the smaller signing budget spends 601 raw verifier hashes. The gas values are descriptive estimates from Sage. Neither gas nor verifier hashes restrict the Regime B feasible set. [Single-tree baseline](../single-tree/README.md) · [Pinned Sage rerun](sage-results.jsonl)

## Exact model

For both families, `w^l≥2^128` and the fixed-sum WOTS layer contains at least one word. WOTS signer trials are `⌈w^l/ν⌉`, where `ν` is the cardinality of that actual finite layer. All subtree and trial terms use the source's expected signer-work formulas.

PORS+FP uses the canonical left-filled Octopus tree, the exact favorable-subset count and rounded PORS trials. Its cutoff is the first member of the 20-step window accepted by the study's strict gas-ratio rule, with the prescribed final fallback. The initial cutoff must be live. For `R∼Binomial(q,2⁻ʰ)` and `t=k·2ᵃ`, its exact risk is `E[C(min(Rk,t),k)]/C(t,k)`, bounded by `2⁻¹²⁸`. The byte formula is `36+16(h+l+k+m)`.

FORS+C uses the effective `k−1` tree occupancy probability, multiplied by `2⁻ᶻ` for forced zeros, with `z≥a`. The signer charges two hashes per expected forced-zero trial, so this includes `z=a` and its modeled extension. The byte formula is `36+16(h+l+(k−1)(a+1))`. Both families use the study's uniform-digit and classical occupancy models. [Pinned study implementation](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6) · [Deployment occupancy model](https://github.com/nconsigny/SPHINCs-/blob/213a5539ddffb3d1678d15ac9fed3e0299237931/docs/SECURITY-ANALYSIS.md)

## Reproduce

The pinned Lean 4.36.0 trust-zero run passed, and all six kernels accepted the same 43,951,200-byte export. [Kernel verification report](kernel-report.json) The Mathlib baseline audit checked 9,714 reachable declarations and found `propext`, `Classical.choice`, and `Quot.sound`. [Dependency and axiom audit](audit.json)

The Lean file contains the definitions, attaining profiles, and universal lower bounds. It imports only Mathlib. Run the standalone Docker replay on Linux with the [pinned verifier checkout](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7) and its locally built `open-math-full-lean` image.

```sh
python3 verify.py /path/to/verifier --output replay-evidence.json
```

This compiles `SignerOneBytes.minima` with trust level zero and records the source, exported proof and baseline digests. The replay uses an allowance of 12 GiB for the compilation, con-leche and con-ron. The standalone proof has a separate resource budget from the native submission envelope.

To replay the reported costs, use SageMath 10.6 from the pinned study checkout. The script checks the study inputs by Git blob digest and supplies each full-word chain length explicitly. With the working directory set to that checkout, run the following commands. The expected output is in [sage-results.jsonl](sage-results.jsonl).

```sh
sage --preparse costs.sage
sage -python /path/to/signer-only-single/check_sage.py
```
