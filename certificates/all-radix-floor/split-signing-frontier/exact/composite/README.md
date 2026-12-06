# Exact mixed signing frontier checker receipts

This composite records six standalone pinned-release checks of
`FrontierSet.exactFrontier`. The candidate export contains 84,116,787 bytes
and has SHA-256
`482f3d5c7e20e4d45827b7c0938489405e7cac5ca3649d3aa98f082d2ed2d3e6`.
The source archive SHA-256 is
`3070dab672ff8493ec7c8b8b44c4dee76b75bb249eba6a698613dc610b375bfa`.

The five original receipts are leanchecker (CPU 8), leanchecker-paranoid (9),
lean4lean (10), nanoda (11), and verified con-leche (14). Each used one
worker. The sixth receipt is from a separate run of con-ron (CPUs 20 and 21),
using `/opt/lean/bin/con-ron --verified --jobs=2 /input/proof.ndjson`.
It accepted 13,765 declarations in 2,539.596 seconds and exited zero.
All six used the same pinned standalone runner
`4cd10bc387afe9329086056296b63b1dfd11802f4649692ed81c03e95c512e20`,
a 7,200-second per-check limit, 24 GiB virtual address space, read-only
proof/toolchain mounts, a private temporary filesystem, and a private
network namespace. Kernel and version-probe stdout and stderr are included
alongside their unchanged JSON reports. The fresh Mathlib-only baseline audit
permits `propext`, `Classical.choice` and `Quot.sound`.

Place the exact `checked-source.zip` alongside this directory and run
the receipt verifier with Python 3.11 or later:

```sh
python3 -B verify_receipts.py package/minima-evidence.json \
  package/kernel-receipts.zip ../checked-source.zip
```

With the rebuilt exports available, add
`--candidate path/to/candidate.ndjson --baseline path/to/baseline.ndjson`
to hash the actual files. For a clean rebuild and replay instructions, see
the README packaged in `checked-source.zip`. The composite verifier validates
the recorded command, worker count, CPU mask, limits, binary and runner pins,
and raw log digests for each checker. It verifies evidence without rerunning
Lean or the checkers.
