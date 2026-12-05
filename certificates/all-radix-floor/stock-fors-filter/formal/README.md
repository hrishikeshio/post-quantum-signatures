# Exact FORS+C minimum under the stock Sage predicate

**Hrishikesh Huilgolkar (@hrishikeshio)**

At 1,048,576 signing queries the smallest full-word FORS+C signature that passes the stock Sage risk test and the two hash budgets has **3,288 bytes**. It also meets the study's 189,168-gas limit. The minimum stays the same when the search requires at least two layers. [Lean theorem](StockMinimum.lean)

| Layers | Tree and WOTS parameters | Signing hashes | Verifier hashes | Modeled gas |
|---:|---|---:|---:|---:|
| 2 | `h=24, k=8, a=z=16, w=20, l=30, S=422` | 9,532,368 | 445 | 175,341 |

The theorem uses the pinned signer's rule `z=a`, a 10,000,000 expected signing-hash budget and a 450-hash verification budget. It quantifies over all integer radices of at least two, all chain lengths that cover 128 bits, every nonempty fixed-sum WOTS word set, and every positive layer count that divides the total height. The lower bound uses both hash budgets and therefore holds when the gas cap is added. The displayed two-layer witness attains the bound under every stated combination. [Pinned study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6) · [Sage witness replay](../sage-results.jsonl)

The stock Sage dispatcher uses the occupancy probability for all `k` FORS trees. The Wave 3 deployment predicate accounts for `k−1` transmitted trees and `z` forced zero bits. With both verifier limits and the fixed signer rule, the latter gives a 3,272-byte minimum at the same signing budget. PORS+FP can reach 3,000 bytes with the raw hash cap alone. Adding the source gas cap raises its minimum to 3,544 bytes. These are results for the study's classical risk and cost models. [Comparison of predicates](../README.md) · [Joint gas-cap proof](../../gas-cap/README.md)

`StockMinimum.minimum` uses the same feasible set for the attaining signature and the universal lower bound. The lower proof partitions the candidate geometry and excludes 27 parameter regions using lower bounds on the exact binomial risk. The remaining integer cost inequalities exclude every smaller signature. The upper proof imports the witness argument from PR 153 into the standalone source and checks its WOTS word count, expected signer work and gas. [PR 153](https://github.com/MuncleUscles/post-quantum-signatures/pull/153) · [Verification receipt](minima-evidence.json)

To replay on Linux with Docker, build the `open-math-full-lean` image from the pinned verifier checkout and run the command below. The receipt records the exact standalone Linux export, dependency audit and six checker exits. [Pinned verifier](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7)

```sh
python3 verify.py /path/to/pnp.fun --kernel-memory-gib 24 --con-ron-jobs 1 --output local-replay.json
```
