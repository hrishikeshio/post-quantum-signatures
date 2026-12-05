# Signature sizes when the verifier has a gas budget

**Hrishikesh Huilgolkar (@hrishikeshio)**

Giving the verifier a **189,168-gas budget** and removing the separate 450-hash limit changes which signatures fit. With 65,536 signing queries the smallest signature across all layer counts stays at **2,980 bytes**. At 1,048,576 queries, the smallest signature drops from **3,256 to 3,160 bytes** when FORS+C can use extended grinding. The signer still performs at most 10,000,000 expected hash calls. [Comparison with all three limits](../gas-cap/README.md)

| Signing queries | Allowed layers | FORS+C grinding | Minimum bytes | Attaining family | Modeled gas |
|---:|---|---|---:|---|---:|
| 65,536 | Any or exactly one | Either | 2,980 | PORS+FP | 178,569 |
| 65,536 | At least two | `z=a` | 3,016 | FORS+C and PORS+FP | 188,273 for both |
| 65,536 | At least two | `z≥a` | 2,984 | FORS+C | 186,596 |
| 1,048,576 | Any or at least two | `z=a` | 3,192 | FORS+C | 186,234 |
| 1,048,576 | Any or at least two | `z≥a` | 3,160 | FORS+C | 184,168 |
| 1,048,576 | Exactly one | `z=a` | 4,084 | FORS+C | 170,987 |
| 1,048,576 | Exactly one | `z≥a` | 3,908 | FORS+C | 172,249 |

At the lower signing budget, the 2,980-byte PORS+FP signature wins by four bytes over the 2,984-byte FORS+C candidate. At the higher budget, a 3,160-byte FORS+C signature uses 501 raw verifier hashes and stays within the gas limit at 184,168. The two single-tree FORS+C optima at the higher budget already met the 450-hash cap. No single-tree PORS+FP profile at the higher signing budget fits the gas limit, including after the raw hash restriction is removed.

Gas uses the pinned study’s operation-count regression and EIP-7623 calldata model. The estimates assume all signature bytes are nonzero and exclude the 21,000 transaction base. The study's FORS+C signer sets `z=a`. The extension charges two extra hashes per additional expected forced-zero trial. The proof uses full-word 128-bit capacity, all integer radices, classical risk predicates, and exact rational Octopus cutoffs. These are model results. [Pinned study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6) · [FORS+C Sage results](fors/sage-results.jsonl)

`GasOnlyBytes.results` covers the two families both separately and together. The standalone Linux checks use the Lean 4.36.0 release kernels on one serialized proof. The separate Mathlib audit covers 11,959 reachable declarations. The receipt lists the proof digest and each kernel's command, exit code and memory limit. The archive contains the original checker reports, output streams and audit record, including the initial memory-limited attempts. [Lean source](GasOnlyMinima.lean) · [Proof receipt](minima-evidence.json) · [Original reports and logs](kernel-receipts.zip)

For a Docker replay, build the `open-math-full-lean` image from the pinned verifier checkout. The command below allows 24 GiB per container, uses one Lean compilation thread and runs all six kernels in sequence, with one worker for each of con-leche and con-ron. The recorded Linux run applies a per-process virtual-memory limit. Docker counts memory at the container level. [Pinned verifier](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7)

```sh
python3 verify.py /path/to/pnp.fun --kernel-memory-gib 24 --con-ron-jobs 1 --output local-replay.json
```
