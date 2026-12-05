# Attained mixed-layer PORS+FP gas minima

**Hrishikesh Huilgolkar (@hrishikeshio)**

`MixedGasMinima.lexicographic` verifies the minimum signature size and, among signatures of that size, the minimum calibrated verifier gas. It applies under either the stock or effective FORS security rule. At both minimum byte sizes, the strict FORS lower bound rules out a FORS+C tie.

| Signing queries | Minimum bytes | Raw verifier hashes of witness | Calibrated source operations | Minimum modeled gas |
| ---: | ---: | ---: | ---: | ---: |
| 65,536 | 2,792 | 448 | 642 | 205,469 |
| 1,048,576 | 2,984 | 441 | 657 | 211,454 |

The proof uses the same mixed-profile feasibility model, 10,000,000 signing hashes, and 450 raw verifier hashes. Each concrete witness uses the checked full-capacity words and the actual first qualifying Octopus cutoff. Calibrated gas follows the published regression with ties-to-even rounding and all-nonzero calldata bytes, excluding the transaction base.

The theorem compiled at trust level zero. Its serialized proof is 66,192,199 bytes with SHA-256 `b1531070dec9f46a6bf616e4e51161631af262c015b7c6464422c6e7bd4f45f0`. The fresh library audit traced 12,435 declarations. It found 3,004 outside the trusted baseline and only the three standard axioms. [Size and gas theorem](MixedGasMinima.lean) · [Gas lower bound](MixedGasTie.lean) · [Build log](elaboration.log) · [Dependency audit](dependency-audit.json)

**All six pinned local checker runs accepted the same serialized proof.** The runs used leanchecker, its paranoid mode, lean4lean, nanoda, con-leche and con-ron. Each exited with status zero. The receipt archive includes the individual commands, binary hashes, process output and timings. [Six-checker results](minima-evidence.json) · [Receipt archive](kernel-receipts.zip)

A separate build extracted the published archive into an empty directory and recompiled all 61 research modules at trust level zero. Its exported theorem matched the 66,192,199-byte input to the six checkers byte for byte. [Clean rebuild record](clean-rebuild.json)

TrackZone1 introduced the original 2,984-byte construction. The witness using independent radices lowers its modeled gas from 213,007 to 211,454, while expected signing work rises from 9,239,482 to 9,888,063 hashes. At the lower signing volume the previous uniform witness used 205,663 modeled gas. [TrackZone1's construction](https://github.com/MuncleUscles/post-quantum-signatures/pull/154) · [Exact signature-size proof and witness parameters](../split-universal/README.md)

At the same 2,984-byte size, three other parameter choices reduce both modeled verifier gas and expected signing work relative to TrackZone1's original witness. One uses 212,036 gas and 9,217,353 signing hashes. [Signing-work and verifier-gas tradeoffs at both byte minima](../split-signing-frontier/README.md)

## Replay

To verify the archived receipts and their binding to all 61 source modules with Python 3.11 or newer, run the following command from this directory.

```sh
python3 verify_receipts.py minima-evidence.json kernel-receipts.zip checked-source.zip
```

The [complete source archive](checked-source.zip) adds seven Lean modules to the original 54 byte-minimum modules. The [manifest](sources.json) records every module hash. To replay it, use Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, the release archive pinned in `pins.json`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and verifier protocol checkout `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`. The replay requires Python 3.11 or newer and bubblewrap.

```sh
echo 'ad46c106e13938ebe905468d55b5162de404ddba167c8dc05f68fae51803a856  checked-source.zip' | sha256sum -c -
unzip checked-source.zip -d mixed-gas-proof
cd mixed-gas-proof
bundle="$PWD/source-bundle"
out=/path/to/fresh-output
release=/path/to/lean-release
mathlib=/path/to/pinned-mathlib
verifier=/path/to/pinned-verifier
export MIXED_BUILD_CPU=4
for stage in compile export audit; do
  bash replay.sh "$stage" "$bundle" "$out" "$release" "$mathlib" "$verifier"
done
names=(leanchecker leanchecker-paranoid lean4lean nanoda con-leche con-ron)
for name in "${names[@]}"; do
  bash replay.sh kernels "$bundle" "$out" "$release" "$mathlib" "$verifier" \
    --names "$name" --cpus "$MIXED_BUILD_CPU" --attempt "$name"
done
bash replay.sh seal "$bundle" "$out" "$release" "$mathlib" "$verifier" \
  --names "${names[@]}" --attempts "${names[@]}"
```

The fresh baseline imports only Init and the named Mathlib modules. The audit checks that both the gas proof and earlier byte and risk research lemmas remain outside that trusted baseline. Each checker uses its pinned release binary, one CPU, a 24 GiB virtual address-space ceiling, and a 7,200-second checker-specific deadline. Both CON checkers run in verified mode with one worker.
