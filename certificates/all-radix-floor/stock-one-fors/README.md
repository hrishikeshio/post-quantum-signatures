# One FORS tree cannot meet either verifier budget

**Hrishikesh Huilgolkar (@hrishikeshio)**

Under the stock Sage FORS security predicate, a profile with one FORS tree that meets the 128-bit security threshold and the 10,000,000-hash signer cap needs at least **4,088 bytes, 451 raw verifier hashes and 189,306 modeled gas**. This holds for every positive query count, all positive uniform hypertree layer counts, every integer radix at least two, all live digit sums in words of full 128-bit capacity, and every grinding choice `z≥a`. Each of the three figures is a lower bound. The proof leaves the attainable minimum of this family open. [Self-contained Lean submission, PR 158](https://github.com/MuncleUscles/post-quantum-signatures/pull/158)

`k=1` specifies one FORS tree. A single hypertree layer is `d=1` and can have several FORS trees. Under the 450-hash verification budget, for example, a single layer with 13 FORS trees attains 4,084 bytes at 1,048,576 signing queries. [Stock single-layer witness](../stock-fors-single/README.md)

The first query forces `h+a≥128`, and the signer budget forces `a≤22`. With hypertree height at least 106, the WOTS chains must leave very few steps for the verifier. At 29 or fewer steps per layer, bounding the population of the fixed-sum word set by a binomial coefficient excludes every word length. At 30 or more, the raw verifier limit permits at most ten hypertree layers. A finite integer check then excludes the remaining cases. Run `python3 screen.py` to reproduce that count. [Independent integer check](screen.py) · [Expected output](screen.json)

The calibrated gas result uses both the raw-hash bound and a separate byte bound. The minimum possible bill at 4,088 bytes and 451 raw hashes uses 452 charged operations. The Sage estimator gives 189,306 gas under its all-nonzero calldata convention, excluding the transaction base. This exceeds the 189,168-gas cap by 138 gas, so eliminating the separate raw-hash constraint also leaves the one-FORS-tree family infeasible under that gas cap. [Study gas calculation](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L636-L734)

## Consequence for parameter searches

The stock-model size searches that previously started at two FORS trees already cover every feasible positive tree count whenever either verifier cap applies. With a 189,168-gas cap at 1,048,576 signing queries, the exact combined floor is 3,192 bytes when raw hashes are unrestricted. Adding the 450-hash cap raises it to 3,288 bytes. A single hypertree layer requires 4,084 bytes in both cases. At 65,536 queries the two corresponding combined floors are both 2,980 bytes. The same conclusion applies to additional grinding in the stock predicate because raising `z` leaves verification, size and stock risk unchanged and increases signing work. [Stock minima by cap and layer count](../stock-fors-filter/README.md) · [Extra-grinding proof](../stock-extra-grind/README.md)

The upstream PR contains the standalone artifact, including the fixed-sum count bound, stock binomial risk and complete proofs. Run `pnp check research/submissions/stock-single-fors-raw-infeasible.json --lean` from its exact head to replay the native result. These results characterize the study's cost and security equations. [Submitted source and record](https://github.com/MuncleUscles/post-quantum-signatures/pull/158/files)

The hosted verifier accepted the theorem with all six kernels. [Official verification run](https://github.com/MuncleUscles/post-quantum-signatures/actions/runs/47559736189)
