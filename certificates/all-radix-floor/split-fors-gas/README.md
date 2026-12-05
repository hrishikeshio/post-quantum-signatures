# Nonuniform FORS+C signatures under verifier gas caps

**Hrishikesh Huilgolkar (@hrishikeshio)**

The search compares full-word FORS+C with independent layer heights, radices, lengths, and digit sums. It uses a 10,000,000 expected signing-hash ceiling and 189,168 calibrated EIP-7623 gas. The first regime also caps raw verifier work at 450 hashes. The stock predicate uses vanilla FORS risk and `z=a`. Effective fixed grinding uses the omitted-tree risk with `z=a`; effective extended grinding permits `z≥a`. Every regime covers all positive `k` and all positive layer counts. [Raw-only split FORS proof](../split-fors/README.md) · [Uniform stock predicate and model](../stock-fors-filter/README.md)

Each q20 witness below attains the minimum byte count for the stated regime. Its gas is minimum among byte-minimal FORS+C witnesses, with signer work as the next tie-break. Each has exactly two layers, so the same minima hold in the multiple-layer scope.

| Caps | Risk and grinding | Bytes | Gas | Raw hashes | Signer hashes | `(h,k,a,z)` | Layer profiles `(u,w,L,S)` |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| Gas and raw | Stock fixed | 3,272 | 176,056 | 450 | 9,893,659 | `(24,8,16,16)` | `(12,24,28,481)`, `(12,18,31,389)` |
| Gas and raw | Effective fixed | 3,256 | 172,692 | 434 | 9,976,582 | `(24,7,18,18)` | `(12,18,31,376)`, `(12,16,32,341)` |
| Gas and raw | Effective extended | 3,224 | 173,151 | 439 | 9,975,098 | `(25,8,15,20)` | `(12,20,30,410)`, `(13,16,32,344)` |
| Gas only | Stock or effective fixed | 3,192 | 186,234 | 509 | 9,922,654 | `(24,8,16,16)` | `(12,27,27,522)`, `(12,27,27,522)` |
| Gas only | Effective extended | 3,144 | 187,602 | 520 | 9,952,802 | `(22,8,16,20)` | `(11,31,26,585)`, `(11,27,27,524)` |

At q16, there is no nonuniform FORS+C profile of at most 3,016 bytes under both caps, or at most 2,980 bytes under the gas cap alone, in any of the three regimes. At the inclusive 2,984-byte gas-only ceiling, stock and fixed effective still have no profile. Extended effective attains **2,984 bytes** with `h=22,k=7,a=17,z=21` and layers `(11,27,27,506)` and `(11,27,27,507)`. This two-layer profile uses 9,978,308 signer hashes, 527 raw hashes and **186,401 gas**, which is 2,719 below the 189,120-gas PORS+FP profile at the same byte size.

## Finite search and independent witness replay

Every signature has at least 32 bytes. Gas is nondecreasing in both bytes and operation count. At 32 bytes, the gas cap permits at most 785 calibrated operations, hence **784 raw hashes** since FORS+C charges one extra operation. Recomputing the integer length and deficit bounds at this absolute envelope gives a minimum full-word layer length of **17**. The raw-450 bound gives minimum length 19. After fixing a total word length, the actual byte size gives a tighter raw envelope via the exact round-to-nearest-even source gas rule. Every cell tested has its own bound.

The screen combines the minimum feasible radix at each length, a lower bound on the word attempts, and minimum digit deficits from the unbounded-composition count. It checks the occupancy risk with certified integer intervals for each total height and few-time shape. For extended grinding it uses the lowest secure `z≥a`, which weakly minimizes signing work at that geometry. The final relaxed grid minimizes tilted work over layer height and length allocations. For both caps, the remaining q16 grids have 0, 0 and 3 stock, fixed and extended cells; the q20 grids have 10, 20 and 89 cells. For gas alone through 2,980 and 3,192 bytes, these counts are 0, 1 and 12 at q16 and 5, 7 and 42 at q20. Every surviving grid cell has exactly two layers.

The exact join visits each height and length split, then computes the bounded word coefficient for each viable radix and deficit. If one layer option uses no more signer work and no more deficit than another at the same height and length, the dominated option cannot improve the objectives or make an infeasible pair feasible. Joining the nondominated options exhausts each surviving cell. A separate sliding-window digit DP rechecks each selected cell winner's signer work and its calibrated gas; a directed positive-term occupancy enclosure with rigorous omitted mass independently certifies security.

Run `bash run.sh /path/to/new-output` with Python 3.10 or newer. The runner regenerates all initial and exact grids, compares them with the checked-in JSON, and independently verifies the selected witness of every feasible exact cell. It uses the sibling split-FORS and split-PORS helpers. Set `SPLIT_PORS_SEARCH` and `STOCK_FORS_SEARCH` if those helper locations differ.
