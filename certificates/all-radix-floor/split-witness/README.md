# Two nonuniform PORS+FP witnesses

`SplitWitness.attained` gives two concrete witness tuples. Its type requires canonical full-word capacity, the exact cardinalities of the WOTS+C words of each target sum, the first qualifying Octopus cutoff, the clipped occupancy bound, both signing and raw verification caps, and the exact source-calibrated gas. The gas calculation uses ties-to-even rounding and the EIP-7623 all-nonzero-byte model without a transaction base cost.

| Queries | Layer `(height,radix,length,target)` pairs | `(k,a,m)` | Bytes | Signing hashes | Raw hashes | Source operations | Calibrated gas |
| ---: | --- | --- | ---: | ---: | ---: | ---: | ---: |
| 65,536 | (12,24,28,480), (12,24,28,481) | (9,13,83) | 2,792 | 9,937,264 | 448 | 642 | 205,469 |
| 1,048,576 | (11,24,28,481), (12,20,30,423) | (8,16,95) | 2,984 | 9,888,063 | 441 | 657 | 211,454 |

The proof checks attainment. The accompanying integer enumeration provides the global byte lower bounds separately. [Reproducible enumeration](https://github.com/hrishikeshio/post-quantum-signatures/tree/e0a49a161271bfbd8bfdfa5e57f76fe402033385/certificates/all-radix-floor/split-pors)

Hrishikesh Huilgolkar assembled and checked the two new concrete witness tuples. The proof reuses the packed word and Octopus count lemmas and the q16 occupancy bound from `GasOnlyMinima.lean`. Its SHA-256 is `be17111faf6715ab4840481e371d446a0e56dd9151b0bf88263709bca68227da`. The newly checked q20 occupancy bound expands the unclipped degree-eight polynomial in binomial moments. @TrackZone1 previously proved q20 security for this few-time geometry by a different method and introduced the 11 + 12 height split. [PR #154](https://github.com/MuncleUscles/post-quantum-signatures/pull/154)

The complete proof is split into seven modules to bound memory during Lean replay. It uses Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. In the pinned Mathlib checkout, set `witness_dir` to the absolute path of this directory and run:

```sh
for stage in Core Cdf16 Cdf20 Words Point16 Point20 Attained; do
  LEAN_PATH="$witness_dir:$(lake env printenv LEAN_PATH)" \
    lean --trust=0 -j1 -s 65536 --root="$witness_dir" \
    -o "$witness_dir/$stage.olean" "$witness_dir/$stage.lean"
done
```

## Replay evidence

The local [source replay](elaboration.json) records all seven trust-zero stages. The [dependency audit](dependency-audit.json) compares the selected export with a fresh baseline built from Init and the exact Mathlib imports in Core. The [six-kernel report](kernels/report.json) records the independent serialized-proof checks, all of which passed.

The 37,729,820-byte export has SHA-256 `9392d9a7703e8e8963d40405c9e26bf9fe22f8869d454d651aea74c42a5f6045`. With the compiled sources on `LEAN_PATH`, use the pinned Lean release to recreate it. Load `verify_full_lean` from protocol revision `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7` on `PYTHONPATH` so the exporter includes the same pinned foundations.

```bash
foundation_names=$(python3 -c 'from verify_full_lean import PRIMITIVES, ALLOWED_AXIOMS; print(*PRIMITIVES, *ALLOWED_AXIOMS, sep=chr(10))')
mapfile -t foundations <<< "$foundation_names"
LEAN_PATH="$witness_dir:$(lake env printenv LEAN_PATH)" \
  leanexport Attained -- SplitWitness.attained "${foundations[@]}" > candidate.ndjson
sha256sum candidate.ndjson
```
