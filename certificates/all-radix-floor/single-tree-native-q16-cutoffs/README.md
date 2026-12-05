# Exact q16 Octopus cutoff exclusion

[PR #174](https://github.com/MuncleUscles/post-quantum-signatures/pull/174) proves that none of the 46 cutoff cases in its 15 residual geometries gives a full-word, one-layer PORS+FP signature below 2,980 bytes at 65,536 signing queries. The proof checks both the 10 million signing-hash budget and the 450 raw verification-hash budget. It uses exact canonical Octopus retry counts for four tree shapes, the first passing cutoff rule and a weak-composition bound for WOTS+C. The theorem assumes membership in the 15 rows.

`Geometry16Shared.lean` derives that membership from the full model. `SharedBothFast.lean` invokes the exact assembled native theorem and proves `FullWordSingle16.lower` with no residual-row hypothesis. It also proves `OneTreePors.lower` for both query budgets, using the q20 lower from [PR #169](https://github.com/MuncleUscles/post-quantum-signatures/pull/169). The earlier [standalone proof](https://github.com/MuncleUscles/post-quantum-signatures/pull/137#issuecomment-7440331651) supplies attainment and the joint FORS+C/PORS+FP optimum. This companion does not claim a new numerical optimum.

`FastOctopus.decoded_eq` proves that the bit masks and shifts used in the packed cutoff checks compute the same values as the original modular reduction and division. The dependency audit confirms that this equivalence, the canonical-tree and subset-count equivalences, and all four exact cost computations are reachable in the selected native proof. The simpler WOTS bound suffices because exact retry costs leave two cutoff cases. Current acceptance fails for one. Cutoff 123 already accepts for the other.

## Replay

From this directory, run the following with a built pinned Mathlib checkout, the Linux x86-64 Lean release and official verifier checkout, Python 3.11 or later, and bubblewrap.

```sh
sha256sum -c SHA256SUMS
PORS_CPU=3 bash replay.sh /path/to/new-output /path/to/lean /path/to/mathlib /path/to/verifier
```

The Lean commit is `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` (4.36.0). Mathlib is pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; the verifier is `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`. The release archive must be beside the unpacked release or specified with `PORS_ARCHIVE`. Its SHA-256 is `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`.

| Input | SHA-256 |
| --- | --- |
| Native artifact | `87747ef6420fac75da51674fa5130d8f1aacf278585f7b35650c4c68cce10b12` |
| Serialized selected proof | `3a49ef8bfe12e0a223bde3179cbac1c2f7698a57d9d89ffd9a0139e0c8471226` |
| Fresh Mathlib baseline | `86dc315b5a568836ee0b4d8478311703d4566c64802ecacbf005286d7c670d69` |

The exact rendered native statement is 30,170 bytes. All six local checkers passed on the same export. The CON checkers used verified mode and one worker. The native audit and exact-model bridge found only `propext`, `Classical.choice`, and `Quot.sound`. The [render receipt](receipts/render.json), [bridge log](receipts/SharedBothFast.log), and [six kernel receipts](receipts/kernels/report.json) record these checks.
