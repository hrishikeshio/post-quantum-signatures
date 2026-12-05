# A 3,764-byte lower bound for one-layer PORS+FP signatures

**Hrishikesh Huilgolkar (@hrishikeshio)** · [Formal submission, PR #169](https://github.com/MuncleUscles/post-quantum-signatures/pull/169)

At 1,048,576 signing queries, every one-layer full-word PORS+FP signature needs at least **3,764 bytes** under the study limits of 10 million expected signing hashes and 450 raw verification hashes. The compact theorem admits all positive tree heights and word lengths, all integer radices with 128-bit capacity, and every eligible PORS shape. The earlier standalone certificate already proves the combined optimum and includes a signature attaining the bound. The contribution here is a lower-bound theorem that fits the program's formal-submission format. [Compact theorem](FullWordPors.lean) · [Earlier exact optimum and attaining signature](../single-tree/README.md)

The compact proof allows free Octopus retries and any cutoff at or above the study's starting value. Even with those allowances, 23 insecure endpoints and 25 complementary cases exclude smaller signatures. A separate Lean theorem derives the compact theorem's word-count and work bounds from the exact target-sum definition, signer formula and verifier formula. [Exact-model implication](ModelBridge.lean) · [Trust-zero build output](ModelBridge.log)

The native artifact is 30,396 bytes and its rendered statement is 10,228 bytes. All six local pinned checkers accepted its 27,480,579-byte export. The fresh audit traced 6,687 declarations and found only the three standard axioms. The checks cover the native theorem. The exact-model implication has a separate trust-zero build. [Artifact identities and audit](render.json) · [Checker results](checkers.json) · [Raw checker logs](checker-logs.zip)

The track's six hosted checkers also passed on commit `da72045603c58877cfaf25f3437ab8e574dceae5`. They reported a 10,228-byte statement and an estimated 43,624 bytes of native evidence. [Hosted preflight](https://github.com/MuncleUscles/post-quantum-signatures/runs/145845054121)

## Reproduction

Use the Lean 4.36.0 Linux release and the revisions of Mathlib and the program verifier pinned in the script. Choose an available CPU and a new output directory. The replay checks both Lean modules, rebuilds the native artifact from its source, verifies its SHA-256, audits the exact export and runs the six local checkers.

```sh
PROOF_CPU=3 bash replay.sh "$out" "$lean_root" "$mathlib" "$verifier"
```
