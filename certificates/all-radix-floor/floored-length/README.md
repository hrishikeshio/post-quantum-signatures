# Exact signature sizes when the WOTS chain count rounds down

**Hrishikesh Huilgolkar (@hrishikeshio)**

The study article rounds the WOTS word length **up** to cover a 128-bit input. The pinned Sage helper uses floor division. Interpreting that division using exact integers gives a different admissible set, `w^l ≤ 2^128 < w^(l+1)`. The shortest signatures under this convention are **2,760 and 2,936 bytes** with any positive layer count, and **2,948 and 3,732 bytes** with exactly one layer. Each winner uses fewer than 128 bits of radix-word capacity. [Study article, §3.5](https://ethresear.ch/t/sphincs-minus-efficient-stateless-post-quantum-signature-verification-on-the-evm/25165) · [Pinned Sage chain-count helper](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L304-L321)

| Signing queries | Allowed layers | Winning layers | Bytes | WOTS radix / length / sum | h / k / a / cutoff | Expected signer hashes | Verifier hashes | Source-calibrated gas |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 65,536 | Any | 2 | 2,760 | 24 / 27 / 466 | 24 / 9 / 13 / 83 | 9,675,993 | 431 | 201,655 |
| 1,048,576 | Any | 2 | 2,936 | 24 / 27 / 463 | 24 / 8 / 16 / 95 | 9,981,219 | 448 | 212,045 |
| 65,536 | One | 1 | 2,948 | 13 / 34 / 281 | 14 / 10 / 16 / 124 | 9,765,487 | 278 | 185,825 |
| 1,048,576 | One | 1 | 3,732 | 13 / 34 / 285 | 14 / 13 / 16 / 170 | 9,990,057 | 323 | 216,042 |

Each optimum uses PORS+FP. The comparable full-word results are 2,792 and 3,000 bytes with any number of layers and 2,980 and 3,764 bytes with one layer. All eight comparisons impose the same 10,000,000 expected signing-hash and 450 verification-hash limits.

## What the theorem checks

`FloorSizes.minima` proves attainment and a universal lower bound for the same feasible set. The proof covers all integer radices of at least two, every positive layer count dividing the total height, every attainable target digit sum, the canonical left-filled PORS tree and every FORS+C grinding parameter `z ≥ a`. It uses the study's classical occupancy predicates and its uniform-radix-word grinding cost. For all four winners it derives the selected cutoff, exact signer and verifier work, and the clipped PORS security inequality.

The exact floor formula resolves the integer-length question independently of Sage's symbolic floor-division behavior at non-power-of-two radices. It does not supply an injective encoding of arbitrary 128-bit inputs into these winning words or a security reduction for such an encoding. The gas figures evaluate the study's calibrated model with all signature bytes treated as nonzero and the 21,000 transaction base excluded.

## Replay

All six pinned kernels accepted the 53,179,505-byte export of `FloorSizes.minima`. A fresh export from the pinned Mathlib revision then passed the dependency and axiom audit on exactly the same proof bytes. The audit followed 10,983 declarations and found only the three allowed axioms. The kernels ran in the pinned Docker image, and the baseline used the official pinned Linux Lean release in Ubuntu WSL. The hosted preflight on PR 147 checks the smaller one-tree theorem named in that PR. [Completed standalone verification](minima-evidence.json) · [Kernel-stage receipt](kernel-receipt.json) · [Hosted one-tree preflight](https://github.com/MuncleUscles/post-quantum-signatures/actions/runs/47536825241)

Use the verifier checkout at `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`, Linux with Docker, and the pinned `open-math-full-lean` image.

```sh
python3 verify.py /path/to/pnp.fun --kernel-memory-gib 12 --con-ron-jobs 8 --output minima-evidence.json
```

The standalone replay uses the six pinned binaries in verified mode, checks the declarations and axioms against Mathlib, and allows two hours. Con-leche uses one worker and con-ron uses eight. Both have a 12 GiB memory allowance. The platform's native verifier has separate resource limits. [Verifier source](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7)

With SageMath 10.6 in the pinned study checkout, run `sage --preparse costs.sage`, then `sage -python /path/to/check_sage.py`. The script computes with an explicitly supplied floor length and checks all four rows. The reference output is in `sage-results.jsonl`.
