# Exact source-calibrated EIP-7623 minima

Hrishikesh Huilgolkar (@hrishikeshio)

`GlobalGas.calibrated_minima` proves that each value below is the least gas cost in the union of the full-word FORS+C and PORS+FP feasible sets. The same predicate defines the witness and the universal lower bound. It includes single trees, all positive subtree heights and layer counts, every integer radix of at least two, every length satisfying the full 128-bit capacity condition, and every nonempty fixed-sum word layer. The signer budget is 10,000,000 hashes and the verifier budget is 450 raw hashes. [Lean theorem and feasible sets](GlobalGas.lean)

| FORS+C forced-zero rule | 65,536 signing queries | 1,048,576 signing queries |
|---|---:|---:|
| Pinned signer, z=a | 135,191 | 153,920 |
| Extended signer, z≥a | 134,547 | 153,705 |

The four witnesses use FORS+C. PORS+FP retains its clipped binomial expectation, its left-filled tree, its exact favorable-subset count and its twenty-candidate cutoff rule. Its lower bound holds even under a weaker condition on the cutoff. FORS+C uses the effective risk of its k−1 signed trees with the probability of matching the forced zeros. The extension charges two hashes per additional grinding attempt. Gas follows the pinned study estimator for all-nonzero calldata, with the transaction base excluded. These are results about the study’s classical security predicate and uniform-digit model. The alternate headline formula is treated separately. [Sage comparison and complete parameter tuples](../README.md) · [PORS lower bound](../pors/formal-note.md)

The reproducible standalone check compiles Lean, exports the selected theorem to serialized proof data, checks it using six independently invoked kernels and audits the transitive declarations against the pinned baseline. The combined source exceeds the track’s 30,000-byte native submission limit. PR 142 selects the four attainable witnesses for its size-limited artifact. The standalone replay used a 12 GiB allowance for con-leche and con-ron. The default 4 GiB container ran out of memory in con-leche. The isolated checker binaries, proof data and axiom policy are the same. [Standalone replay report](global-gas-replay.json) · [Source component digests](GlobalGas-pins.json) · [PR 142](https://github.com/MuncleUscles/post-quantum-signatures/pull/142)

To reproduce on Linux with Docker, run the following from this directory.

```sh
git clone https://github.com/MuncleUscles/pnp.fun.git verifier
git -C verifier checkout 5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
bash verifier/github/build-full-lean.sh
python3 verify_gas_theorem.py verifier --kernel-memory-gib 12 --output local-replay.json
```
