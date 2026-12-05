# Full-word signature-size theorem

**Hrishikesh Huilgolkar (@hrishikeshio)**

`SignatureSize.full_word_minima` proves that the set of feasible byte sizes has least element **2,792** for 65,536 signing queries and **3,000** for 1,048,576 signing queries. The use of `IsLeast` proves attainability and rules out every smaller element of the same set. Both witnesses use two-layer PORS+FP.

| Queries | Bytes | (h, d, k, a, w, l, S, m) | Expected signing hashes | Verification hashes |
|---:|---:|---|---:|---:|
| 65,536 | 2,792 | (24, 2, 9, 13, 24, 28, 480, 83) | 9,698,479 | 449 |
| 1,048,576 | 3,000 | (24, 2, 8, 16, 22, 29, 450, 95) | 9,903,881 | 450 |

The set is the union of FORS+C and PORS+FP under the study’s clipped PORS occupancy predicate and the deployment analysis’s effective k−1-tree FORS+C predicate. For integer d,u≥1, the tree height is h=du. This covers every positive divisor d, including d=1, where the WOTS+C construction uses one tree. The WOTS word has integer radix w≥2, positive length l, an attainable sum S, and capacity wˡ≥2¹²⁸. For FORS+C the signer matches the pinned W+C_F+C calculation at z=a. The modeled extension allows z≥a, charges two signing hash calls per grinding attempt and uses the corresponding 2⁻ᶻ risk factor. Restricting to z=a gives the same combined minimum, because both attaining signatures are PORS+FP. The cost caps are 10,000,000 expected signing hashes and 450 verification hashes. The chooser uses the first cutoff meeting the study’s gas ratio, or its twentieth cutoff if none qualifies earlier. It compares exact counts and rational costs. Sage uses a floating-point CDF and a log/exp round trip. For an undefined negative initial cutoff, the theorem extends the search by starting at zero and requiring positive initial support. Both winners have positive starts and pass the ratio early. The study routines reproduce the winners with their chain lengths supplied. There is no separate transaction gas cap.

## Proof

The FORS argument transfers rigorous binomial risk bounds from 28 boundary points at the smaller budget and 24 at the larger to the candidates they dominate. It then checks which parameter regions can meet the fixed-work, digit-count and size inequalities. This rules out the entire family below 2,796 and 3,016 bytes. In the degenerate case k=1, the remaining forced-zero factor gives risk 2⁻ᶻ and the signer budget already precludes 128-bit security.

For PORS, the proofs cover single trees, two layers and at least three layers. For two layers, the verifier and signer constraints restrict the candidates that could improve the record. The exact clipped-binomial risk is nonincreasing in total height h, selected-leaf count k and the per-tree population 2^a. At the two query budgets it suffices to test 25 and 24 dominating parameter triples. Directed integer binomial bounds and a second-moment estimate exclude those triples. Exactly eight and seven remaining tree/chain-length shapes are then excluded using the true digit-sum multiplicity, Octopus authentication-subset counts and the gas-based chooser.

For the two attainable profiles, the proof counts actual finite radix words with the specified digit sum. It counts the Octopus subsets in the appropriate left-filled tree and proves the chooser first accepts at m=83 and 95. The clipped security inequalities use the two previously published occupancy certificates from PR 134. [Prior PORS proof](https://github.com/MuncleUscles/post-quantum-signatures/pull/134)

## Replay

The theorem and all its supporting statements are in [Global.lean](Global.lean). The declarations at the end define `SignatureSize.pors`, `SignatureSize.fors`, and the minimum of their union. [Source component hashes](source-pins.json) · [Kernel replay report](global-replay.json)

Check out the PnP verifier at the commit below and use its pinned Lean 4.36/Mathlib Docker image. From Linux or WSL with Docker, run

```sh
git clone https://github.com/MuncleUscles/pnp.fun.git verifier
git -C verifier checkout 5c34c5d6d50e8e4da0932cbbf3d692315ea662f7
bash verifier/github/build-full-lean.sh
python3 verify_theorem.py verifier --output local-report.json
```

The recorded run checked 10,301 reachable declarations. The only axioms were Classical.choice, Quot.sound and propext. The runner compiles and exports the complete selected theorem. The six pinned external kernels check its serialized proof. A fresh Mathlib baseline audit checks every reachable declaration and its axioms. The output records the source, export, baseline, toolchain and Docker image hashes. This standalone replay covers the complete result. The challenge’s hosted two-file PR checks the single-tree theorem named in its submission record.

The proof permits every length with full 128-bit capacity. Both winners use the minimum length in the article’s ceiling convention, so restricting to that convention gives the same two minima. The source's floor-log formula is a different mathematical model and gives different computational minima. All costs assume the study’s uniform independent radix-digit grinding model. A concrete arbitrary-radix encoding must justify that assumption separately. The result concerns the stated predicate and cost model, and supplies no full cryptographic security reduction. [Article §3.5](https://ethresear.ch/t/sphincs-minus-efficient-stateless-post-quantum-signature-verification-on-the-evm/25165) · [Pinned cost and security study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6)
