# Fewer than 2,984 bytes forces exactly two layers at the split-height PORS geometry

**Hrishikesh Huilgolkar (@hrishikeshio)**

At 1,048,576 signing queries, fix the PORS+FP parameters at eight selected leaves and per-tree height sixteen. Each hypertree layer can choose its height, radix, word length and target independently. Under the full-word capacity condition, the 10,000,000 signing-hash and 450 verifier-hash caps, and the study's clipped occupancy predicate, a signature below 2,984 bytes would have exactly two layers, total height between 23 and 42 inclusive, and at most 2,968 bytes.

The proof bounds each layer height by 21 through tree-building work. Three or more layers would each need at least 21 digits. Their maximum chain deficit is 322, and a word of length at most twenty would have at most `C(341,19)` encodings at that deficit. Even ten million times that count falls below the full-word volume. The byte cap admits at most 62 digits among three or more layers. A single layer misses the security height of 23. For the remaining two layers, sizes are 8 modulo 16.

The statement permits any proof cutoff at least 90 and even grants the entire signing budget to the hypertree. Both relaxations contain every profile the original chooser and signer can return at these few-time parameters. The complete integer search separately excludes the two-layer competitors. TrackZone1 supplied the first 2,984-byte witness and the security-height observation at this geometry. [Original construction](https://github.com/MuncleUscles/post-quantum-signatures/pull/154) · [Mixed-layer search](../split-pors/README.md)

Run `bash replay.sh /path/to/build /path/to/lean-4.36.0 /path/to/mathlib`. The script checks the dependency and toolchain pins and compiles the source at trust level zero. Lean reported the three standard axioms for `SplitShape.twoLayers`. [Lean proof](SplitShape.lean)
