# A 2,792-byte PORS+FP lower bound at nine selected leaves and depth thirteen

**Hrishikesh Huilgolkar (@hrishikeshio)**

At 65,536 signing queries, every feasible PORS+FP signature with `k=9` and `a=13` needs at least **2,792 bytes**. Each layer can choose its own positive height, integer radix of at least two, positive full-capacity word length and attainable target digit sum. The theorem includes a single tree. The study’s clipped occupancy test, its exact Octopus cutoff rule, 10 million expected signing hashes and 450 raw verifier hashes define feasibility. [Lean theorem](SplitQ16Fixed.lean)

Two height-12 layers attain the floor with radix 24, length 28 and target sums 480 and 481. The cutoff is 83. Signing takes 9,937,264 expected hashes, and verification takes 448 raw hashes. [Attaining signatures and six-kernel proof](../split-witness/README.md)

The proof bounds total height using the occupancy test. The cost and digit-count bounds reduce any strictly smaller signature to two layers. Lean checks the actual Octopus counts for all 20 candidate cutoffs and excludes each permitted allocation of the two layers’ lengths and verifier hashes. [Complete proof sources](checked-source.zip)

All six independent checkers accepted the same 38,954,065-byte serialized proof of `SplitQ16Fixed.lower`. Its SHA-256 is `340bf37945b733e909aad9c8e4adff55d489b078f535de3059464e65ce368a0b`. The Mathlib-only audit traced 8,986 reachable declarations. The selected theorem uses only `propext`, `Classical.choice` and `Quot.sound`. [Evidence manifest](lower-evidence.json) · [Kernel outputs and dependency audit](kernel-receipts.zip)

## Reproduction

Unpack the source bundle and follow its README using the pinned Lean 4.36.0 release, compiled Mathlib checkout and verifier checkout.

```sh
unzip checked-source.zip -d q16-proof
cd q16-proof
sha256sum -c SHA256SUMS
bash replay.sh export "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh audit "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh kernels "$out" "$lean_root" "$mathlib" "$verifier"
python3 compose.py "$out"
```
