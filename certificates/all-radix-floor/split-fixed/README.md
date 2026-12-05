# The 2,984-byte lower bound at the original split-height geometry

**Hrishikesh Huilgolkar (@hrishikeshio)**

At 1,048,576 signing queries, eight selected PORS leaves and per-tree height sixteen, every feasible signature needs at least **2,984 bytes**. The Lean proof quantifies over all positive layer counts, including one, and allows an independent height, radix, full-capacity word length and target at each layer. It uses the clipped occupancy rule, the actual Octopus proof-count table and cutoff choice, the 10,000,000 expected signing-hash cap and the 450 raw verifier-hash cap. The lower bound matches TrackZone1's earlier construction. [Original witness](https://github.com/MuncleUscles/post-quantum-signatures/pull/154) · [Global mixed-layer computational result](https://github.com/MuncleUscles/post-quantum-signatures/pull/159)

`SplitFixed.lower` first rules out one layer and three or more layers below the byte ceiling. Every strict two-layer competitor then has at most 2,968 bytes. The tree-work and word-count inequalities leave six length and cutoff cases. Exact digit counts exclude the remaining cases even when the two radices and targets differ. The chooser uses the exact Octopus counts for every cutoff from 90 through 109. [Theorem and feasibility definition](SplitFixed.lean)

The seven source modules depend on Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lean checked the final theorem at trust level zero, with the three standard axioms, in 61.74 seconds. The archive contains the full source set, its hash manifest, the individual checker logs, the independent integer replay and the commands to rebuild the proof. Archive SHA-256 is `42ba164f0c67db22fe81b70096d8e2d455ab61664f906811a6fe39d7043ed61e`. [Complete sources and logs](checked-source.zip) · [Checked theorem receipt](trust-zero.json)

All six pinned release kernels independently accepted the same 42,632,990-byte serialized proof of `SplitFixed.lower`. The Mathlib-only comparison traced 9,505 declarations, including 560 verified outside the trusted baseline. It found only the three standard axioms. The combined kernel time was about 390 seconds. The serialized proof SHA-256 is `b06c3c8052ab8a9749f22fc65d718a3310ec940464de46f503ec4cbe994325f6`. [Six-kernel evidence](lower-evidence.json) · [Individual commands, outputs and baseline audit](kernel-receipts.zip)

```sh
unzip checked-source.zip -d split-proof
cd split-proof
bash replay-proof.sh /path/to/build /path/to/lean-4.36.0 /path/to/mathlib
```
