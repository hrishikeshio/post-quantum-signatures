# Exact SPHINCS− signature sizes with independently chosen layers

**Hrishikesh Huilgolkar (@hrishikeshio)**

The smallest signature is **2,792 bytes at 65,536 signing queries** and **2,984 bytes at 1,048,576 queries** under the study limits of 10,000,000 expected signing hashes and 450 raw verification hashes. These minima allow every positive number of layers, including one. Each layer independently chooses a positive height, an integer radix of at least two, a positive word length with at least 128 bits of capacity, and any attainable target sum. [Main theorem](MixedMinima.lean) · [Parameter and cost definitions](MixedModel.lean)

| Signing queries | Minimum bytes | Layer parameters (height, radix, length, sum) | PORS parameters (k, a, cutoff) | Signing hashes | Raw verifier hashes | Modeled verifier gas |
|---:|---:|---|---|---:|---:|---:|
| 65,536 | 2,792 | (12, 24, 28, 480) and (12, 24, 28, 481) | (9, 13, 83) | 9,937,264 | 448 | 205,469 |
| 1,048,576 | 2,984 | (11, 24, 28, 481) and (12, 20, 30, 423) | (8, 16, 95) | 9,888,063 | 441 | 211,454 |

The Lean theorem `MixedSignature.results` proves that each size is achievable and that every feasible signature is at least that large. Both parts use the same feasibility predicate. It admits PORS+FP with clipped occupancy and the study's first qualifying Octopus cutoff or final fallback. It also admits FORS+C with any positive tree count and depth and any grinding exponent at least the tree depth. The theorem holds separately for the stock FORS risk and the effective FORS+C risk. FORS+C signatures strictly exceed both floors under either rule. The result characterizes these study equations. A full security reduction for a concrete implementation is a separate question. [Attainment](MixedAttainment.lean) · [Exclusion of other PORS parameters](MixedNonfixed.lean) · [Source study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6)

TrackZone1 introduced the first 2,984-byte signature and its height split of 11 and 12. At that size the witness above uses 1,553 fewer modeled gas and 648,581 more signing hashes. The gas column prices all signature bytes as nonzero and excludes the transaction base. The exact byte theorem uses the two hash caps. The integer search independently reproduces the gas comparison over signatures of equal size. The original equal-layer model has minima of 2,792 and 3,000 bytes. Requiring exactly one layer gives 2,980 and 3,764 bytes. [TrackZone1's construction](https://github.com/MuncleUscles/post-quantum-signatures/pull/154) · [Uniform and one-layer results](../README.md) · [Gas comparison](../split-pors/README.md)

## Reproduction

An additional Lean theorem proves the least modeled verifier gas among signatures at each byte floor. It verifies the two attaining gas values and excludes every cheaper parameter choice at that size. [Gas lower bound and attainment](../split-gas-at-minimum-size/README.md)

The archive contains 54 Lean modules in dependency order and the scripts to compile them at trust level zero, export the selected theorem, audit its dependencies and run six pinned checkers. The six comprise five implementations and the paranoid mode of leanchecker. The fresh dependency baseline imports only Init and seven Mathlib modules. The proof export is 60,838,604 bytes and has SHA-256 `4650b45d84aee223ba99b63fa240532af9713e9ca9a62ae373cc0ae348790ef8`. [Source archive](checked-source.zip) · [Per-module hashes and imports](sources.json)

The upstream submission is a research note linked to this standalone proof. With no credited research definitions imported, the program's renderer expands the theorem and its definitions to 71,248 bytes. Its formal-statement limit is 32,768 bytes. [Renderer measurement](native-statement-size.json) · [Measurement script](render_size.py)

The aggregate theorem compiled at trust level zero. The dependency audit traced 11,947 declarations, of which 2,518 lie outside the trusted library baseline, and found only `propext`, `Classical.choice` and `Quot.sound`. A separate clean replay extracted the public archive into a new directory, compiled all 54 modules at trust level zero, and regenerated the exact proof bytes accepted by the six checkers. [Dependency audit](dependency-audit.json) · [Clean rebuild receipt](clean-rebuild.json)

**All six pinned release checkers accepted this exact proof.** leanchecker, leanchecker-paranoid, lean4lean, nanoda, con-leche and con-ron each exited successfully on the same serialized theorem. The archive contains their individual receipts, command lines, stdout and stderr. Its manifest binds each file to the proof digest. [Six-checker results](minima-evidence.json) · [Raw receipts and audit](kernel-receipts.zip)

From this directory, use a Linux environment with the Lean release, Mathlib checkout and verifier revision pinned in the archive. Set the path variables and CPU selections to those available locally.

```sh
echo '5f7b7789f98d646bdfefb84af9e61c8324caf64cdedbc2a80fd6bb76b926b4b6  checked-source.zip' | sha256sum -c -
unzip checked-source.zip -d mixed-proof
cd mixed-proof
bash replay.sh compile source-bundle "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh export  source-bundle "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh audit   source-bundle "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh kernels source-bundle "$out" "$lean_root" "$mathlib" "$verifier" --cpus 10 11 12 13 14 15
bash replay.sh seal    source-bundle "$out" "$lean_root" "$mathlib" "$verifier"
```
