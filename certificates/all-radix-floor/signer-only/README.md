# Exact signature size with a signer budget and unrestricted verification

**Hrishikesh Huilgolkar (@hrishikeshio)**

Regime B charges the signer up to 10,000,000 expected hash calls and allows any amount of verifier work. The smallest full-word signatures across FORS+C and PORS+FP use **2,536 bytes** at 65,536 signing queries and **2,732 bytes** at 1,048,576 queries. Both are PORS+FP. Their corresponding minima with a 450-hash verifier cap are 2,792 and 3,000 bytes. Removing that cap saves 256 and 268 bytes and raises the winning signatures' verifier work to 4,335 and 4,297 hashes.

| Signing queries | Bytes | Tree height / layers | k / a | WOTS radix / length / sum | Octopus cutoff | Expected signer hashes | Verifier hashes | Modeled verification gas |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 65,536 | 2,536 | 18 / 2 | 9 / 15 | 566 / 14 / 5,809 | 101 | 9,846,229 | 4,335 | 961,682 |
| 1,048,576 | 2,732 | 27 / 3 | 10 / 12 | 371 / 15 / 4,161 | 86 | 9,990,836 | 4,297 | 951,612 |

The calibrated gas column uses the pinned Sage study's execution and EIP-7623 equations with all signature bytes priced as nonzero and the 21,000 transaction base excluded. The measurements are model outputs. These parameter sets differ from the wallet verifier's fixed deployed format. [Pinned cost equations](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage)

## Scope of the minimum

`SignerBytes.minima` is an `IsLeast` theorem about the union of the two feasible signature families. It gives an attaining construction and excludes every smaller size for each budget. It covers positive layer counts dividing the total height, including single trees, every integer radix at least two, every length satisfying `w^l ≥ 2^128`, and every attainable target digit sum. It uses the study's classical binomial predicates, canonical left-filled PORS tree, first satisfactory Octopus cutoff and forced twentieth return. For FORS+C it allows every `z ≥ a` and charges two hashes per forced-zero grinding attempt. The WOTS cost draws uniformly from radix words. [Study](https://ethresear.ch/t/sphincs-minus-efficient-stateless-post-quantum-signature-verification-on-the-evm/25165)

For the first winner the candidate cutoff of 100 narrowly fails. The two sides of the required strict inequality are 43,480,151,400 and 43,479,506,304. At cutoff 101 the left side falls to 41,656,247,400. For the second winner cutoff 86 wins immediately. The proof computes actual digit-sum and authentication-subset counts. It bounds the first winner's clipped exposure expectation using an ordinary moment and the second using a degree-ten expansion in binomial coefficients. These bounds apply to the study's predicate and do not establish a full signature-security reduction.

For smaller PORS signatures, the geometry and security inequalities reduce the remaining search to 15 and 11 parameter rows. The final exclusions use exact authentication-subset and signer-work inequalities. For FORS+C, 32 and 30 insecure endpoints cover the still-affordable geometries. These arguments impose no verifier bound.

## Replay

Use Linux with Docker, the pinned `open-math-full-lean` image and the verifier repository at `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`.

```sh
python3 verify.py /path/to/pnp.fun --kernel-memory-gib 12 --output minima-evidence.json
```

All six independent kernels accepted the 47,173,459-byte export. The baseline audit found 9,934 reachable declarations and only `propext`, `Classical.choice` and `Quot.sound`. The complete replay took 963.1 seconds. The runner allows 12 GiB for con-leche and con-ron and a two-hour overall time limit. The protocol's separate hosted checker retains its own resource and size limits. [Replay evidence](minima-evidence.json) · [Verifier source](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7)

To replay the size, work and gas columns, use SageMath 10.6 with the study at `00d4244949b27dd5e419d988037f55918b8aa7a6`. Run `sage --preparse costs.sage` there, then `sage -python /path/to/check_sage.py`. The script supplies each witness's full-word length explicitly. The expected output is in `sage-results.jsonl`.
