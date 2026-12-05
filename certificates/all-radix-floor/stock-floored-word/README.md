# Exact stock signature sizes with a floored WOTS length

**Hrishikesh Huilgolkar (@hrishikeshio)**

`StockFlooredWord.minima` proves the exact minimum for the union of PORS+FP and stock FORS+C under 10,000,000 expected signing hashes and 450 raw verifier hashes. All integer radices at least 2 are admitted subject to a positive length `L`, attainable digit sum, and `w^L ≤ 2^128 < w^(L+1)`. FORS+C has the vanilla occupancy predicate and can use any `z ≥ a`, including `z=a`. The theorem includes every positive `k` and extends the Sage dispatcher model to all integer radices beyond its built-in search list.

| Allowed layers | Queries | PORS+FP witness bytes | h / d / k / a | w / L / S / m | Signer hashes | Verifier hashes |
| --- | ---: | ---: | --- | --- | ---: | ---: |
| Any | 65,536 | 2,760 | 24 / 2 / 9 / 13 | 24 / 27 / 466 / 83 | 9,675,993 | 431 |
| Any | 1,048,576 | 2,936 | 24 / 2 / 8 / 16 | 24 / 27 / 463 / 95 | 9,981,219 | 448 |
| One | 65,536 | 2,948 | 14 / 1 / 10 / 16 | 13 / 34 / 281 / 124 | 9,765,487 | 278 |
| One | 1,048,576 | 3,732 | 14 / 1 / 13 / 16 | 13 / 34 / 285 / 170 | 9,990,057 | 323 |

The four attaining witnesses, exported together as `StockFlooredWord.porsWitnesses`, each have **strictly less than 128 bits of word capacity**. These are minima for the mathematical floor-length convention and carry no full-word encoding or security reduction. The earlier floor theorem gives exact witness cutoff, risk, work and size. [Original floor-length certificate](../floored-length/README.md) · [Pinned Sage helper](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L304-L321)

The stock FORS risk averages the kth power of the single-tree hit probability over the vanilla occupancy count. Risk, size, and raw verifier work are independent of z, and the varying signer term is `2 · 2^z`. A feasible profile therefore remains feasible at `z=a`. For `k≥2`, the stock risk inequality implies the deployed one used by `FloorSizes.minima`. For `k=1`, the first-query lower bound and signer cap force `du ≥ 106`. Under the relaxed 4,084-byte bound and base signer work alone, a finite arithmetic check shows `w^(L+1) ≤ 2^128`, contradicting the floor domain. The independent integer replay examined 1,469 slices, whose largest upper bound on next-word capacity is `4946966739525117513427734375` (92 bits).

## Independent serialized replay

Use Linux x86-64 with Python 3.11 or newer, bubblewrap and the [pinned verifier checkout](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7). Place the official Lean 4.36.0 release archive beside the unpacked release, or set `STOCK_ARCHIVE` to the archive. The expected archive SHA-256 is `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`. The wrapper looks for the exact prior floor source in the sibling `floored-length` certificate or beside the wrapper in the source archive. You can override that location via `FLOOR_SOURCE`.

```sh
export STOCK_CPU=3
export FLOOR_SOURCE=/path/to/FloorMinima.lean
out=/path/to/new-output-dir
lean_root=/path/to/unpacked-lean
mathlib=/path/to/pinned-mathlib
verifier=/path/to/pinned-verifier
bash replay.sh export "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh audit "$out" "$lean_root" "$mathlib" "$verifier"
bash replay.sh kernels "$out" "$lean_root" "$mathlib" "$verifier"
python3 compose.py "$out"
```

The export selects `StockFlooredWord.minima` and the pinned verifier foundations. The audit independently exports a Mathlib-only baseline, checks exact declarations and allowed axioms, and ensures the earlier floor theorem and the stock bridge and exclusion remain untrusted proof dependencies. The six checker invocations read the same digest-bound export under bubblewrap, on one CPU, with a sequential two-hour wall limit and a 24 GiB virtual address-space limit. Both CON kernels use verified mode and one worker. The composer checks all file digests and emits `minima-evidence.json` and `kernel-receipts.zip`.

The source-calibrated gas for the four witnesses in table order is **201,655**, **212,045**, **185,825** and **216,042**. These estimates price nonzero calldata and exclude the transaction base. [Independent Sage replay](../floored-length/sage-results.jsonl) · [Six-kernel receipt](minima-evidence.json) · [Raw verification reports](kernel-receipts.zip) · [Complete replay sources](replay-sources.zip)
