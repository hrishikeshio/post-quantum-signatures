# Complete signing-work and verifier-gas trade-offs at the minimum signature sizes

**Hrishikesh Huilgolkar (@hrishikeshio)**

At 65,536 signing queries, the smallest full-word signature is 2,792 bytes and there are exactly three efficient pairs of expected signing work and verifier gas. At 1,048,576 queries, the minimum is 2,984 bytes and there are exactly six such pairs. A pair is efficient if a signer cannot reduce either cost without increasing the other. The [parameter table](../README.md) gives a working signature profile for each pair.

| Signing queries | Minimum signature | Cheapest verifier | Least signing work |
| ---: | ---: | --- | --- |
| 65,536 | 2,792 bytes | 205,469 modeled gas and 9,937,264 signing hashes | 205,857 modeled gas and 9,491,481 signing hashes |
| 1,048,576 | 2,984 bytes | 211,454 modeled gas and 9,888,063 signing hashes | 212,619 modeled gas and 9,204,026 signing hashes |

At the larger volume, TrackZone1's original 2,984-byte construction uses 9,239,482 expected signing hashes and 213,007 modeled gas. One new profile takes 9,204,902 hashes and 212,231 modeled gas. That saves 34,580 signing hashes and 776 gas under the same calibration. [Original construction](https://github.com/MuncleUscles/post-quantum-signatures/pull/154) · [Three improvements and hosted verification](https://github.com/MuncleUscles/post-quantum-signatures/pull/177)

## What the theorem establishes

`FrontierSet.exactFrontier` combines three facts for each query limit. The stated byte count is the minimum over feasible FORS+C and PORS+FP signatures. FORS+C cannot reach that byte count under either study occupancy rule. At that size, the attainable PORS+FP cost pair is efficient exactly when it belongs to the published list. The statement counts distinct **cost pairs**. Several layer assignments can have the same costs. [Theorem](ExactFrontier.lean) · [Definitions of costs, feasibility and efficiency](FrontierSet.lean)

The model allows any positive number of layers, including one, and independently chosen positive heights, integer radices, lengths with at least 128 bits of word capacity, and fixed digit sums. It uses at most 10,000,000 expected signing hashes and 450 raw verifier hashes. PORS+FP uses the study's clipped-risk rule and cutoff selection. Gas follows the study's verifier calibration with all signature bytes charged as nonzero and excludes the base transaction charge. The result characterizes the study's feasibility and cost equations. [Model and sources](../../split-universal/README.md) · [Single-tree minima](../../single-tree/README.md)

The proof constructs a legal profile for each listed pair. To prove the list complete, it shows that every feasible profile at the minimum size has at least the signing work and verifier gas of some listed pair. The two volume-specific proofs use exact integer bounds on cutoff choice, gas, signing work and WOTS+C word counts. Finally, it checks that no listed pair improves on another in both coordinates. [Lower bound at 65,536 queries](MixedFrontier16.lean) · [Lower bound at 1,048,576 queries](MixedFrontier20.lean) · [Nine attaining profiles](../Frontier.lean)

## Verification

Lean 4.36.0 compiled the combined theorem at trust level zero, with `propext`, `Classical.choice` and `Quot.sound` as its only axioms. The archive contains the complete 87-module research source closure and replay scripts. All 61 research sources used for the earlier gas minimum have identical bytes here. [Build log](elaboration.log) · [Source hashes and imports](sources.json) · [Complete replay archive](checked-source.zip)

The serialized theorem occupies 84,116,787 bytes and has SHA-256 `482f3d5c7e20e4d45827b7c0938489405e7cac5ca3649d3aa98f082d2ed2d3e6`. An audit traced 14,295 declarations, including 4,854 outside the fresh library baseline. The dependency graph reaches both coverage proofs and the individual attainment proof for each of the nine pairs. [Dependency audit](dependency-audit.json)

A second build extracted the published archive into an empty directory and compiled all 87 research modules against the pinned Lean and Mathlib libraries. It reproduced the selected theorem export byte for byte. The build and comparison took 31 minutes and 48 seconds. [Clean build and per-module receipts](clean-rebuild.json)

Verify the source archive with SHA-256 `3070dab672ff8493ec7c8b8b44c4dee76b75bb249eba6a698613dc610b375bfa`. Its README gives the commands for rebuilding from source, exporting the theorem, auditing it against a fresh library baseline, and running the six checkers. Use the Lean, Mathlib and verifier revisions in the archive's `pins.json`.
