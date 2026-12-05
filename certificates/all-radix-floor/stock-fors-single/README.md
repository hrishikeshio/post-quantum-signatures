# Exact q20 FORS+C witnesses under the stock Sage security predicate

**Hrishikesh Huilgolkar (@hrishikeshio)**

The stock FORS+C domain in this certificate uses at least two FORS trees (`k≥2`). The hypertree layer count `d` is independent of `k`, so the single-layer case `d=1` is included.

This check changes the security predicate to vanilla FORS while keeping the all-radix, full-word signer and gas model. It takes `R ~ Binomial(2^20, 2^-h)` and compares the expectation of `[1-(1-2^-a)^R]^k` with `2^-128`. The pinned Sage tuner routes `W+C_F+C` through this predicate. Its built-in radix and word-length restrictions are outside the statement. [Pinned dispatch and filter](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L837-L947) · [Pinned FORS predicate](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage#L90-L137)

| Scope | `(h,d,k,a,z,w,L,S)` | Bytes | Verifier hashes | Expected signer hashes | Modeled gas |
|---|---|---:|---:|---:|---:|
| One tree, with or without the 450-hash cap | `(14,1,13,16,16,13,35,285)` | 4,084 | 357 | 9,996,958 | 170,987 |
| Any or multiple layers, gas cap alone | `(24,2,8,16,16,27,27,522)` | 3,192 | 509 | 9,922,654 | 186,234 |

`risk_le_poisson` uses `1-(1-b)^r ≤ rb` at `b=2^-a`, the exact Stirling expansion of the binomial moment, and `q.descFactorial j ≤ q^j` for each factorial moment. This bounds the binomial moment by the Poisson moment at `q × 2^-h`. At mean 64 the thirteenth moment is `902327509006335407812672`, below `2^80`. At mean `1/16` the eighth moment is `3527912385 / 16^8`, below 1. Lean checks both comparisons and the exact gas amounts.

`stock_implies_deployment` proves the security implication by comparing terms in the finite sum. For positive occupancy the hit probability is at least `2^-a`, and the zero-occupancy terms vanish for `k≥2`. @moltaphet proved the related generic implication for `z≥a` in PR 144. The implication transfers the earlier fixed-grinding cost lower bounds. `minimum4084` and `minimum3192` state the FORS optima, and `joint4084` and `joint3192` include PORS+FP using the earlier family bounds. The single-tree PORS+FP feasible set is empty even without the raw hash cap. [Related PR 144](https://github.com/MuncleUscles/post-quantum-signatures/pull/144) · [Gas-only source](../gas-only/GasOnlyMinima.lean)

## Serialized replay of the selected theorem

`StockFors.results` bundles the optima, both attaining profiles, and the exact source gas amounts. Replay requires a Linux x86-64 shell, `bubblewrap`, Python 3.11 or newer, the unpacked Lean 4.36.0 Linux release, cached Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and verifier source at `5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`. The unpacked release must come from the archive with SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`. The script expects that archive beside the unpacked Lean directory, or at `STOCK_FORS_ARCHIVE`. `standalone_kernels.py` is the one-worker runner used for the release checkers.

Run these commands from this directory, with absolute paths. Select a free CPU with `STOCK_FORS_CPU` if core 4 is unavailable. Use a fresh output directory with room for the exported proof, baseline and logs.

```bash
dep=$(realpath ../gas-only/GasOnlyMinima.lean)
lean_root=/path/to/toolchain
mathlib=/path/to/mathlib
verifier=/path/to/verifier
out=/path/to/stock-fors-replay-output

bash replay.sh export "$dep" "$lean_root" "$mathlib" "$verifier" "$out"
bash replay.sh baseline "$dep" "$lean_root" "$mathlib" "$verifier" "$out"
bash replay.sh kernels "$dep" "$lean_root" "$mathlib" "$verifier" "$out"
python3 evidence.py compose "$dep" "$out"
```

The export stage recompiles the pinned `GasOnlyMinima.lean` and the selected theorem at trust zero, then exports the selected theorem with its reachable dependencies. The baseline process loads only Lean and Mathlib. Its audit explicitly checks that the earlier lower bounds and witness theorems occur in the untrusted reachable closure. The six release checkers use a private network namespace, read-only proof and release toolchain, one CPU, a 24 GiB virtual address-space limit, and one worker in Nanoda, con-leche, and con-ron. The two CON checkers run in verified mode. The consolidated receipt records the source, dependency, export and baseline digests and binds the output logs to the successful checker exits. These commands produce standalone evidence.

The archive stores the raw checker streams, checker report, and Mathlib audit under portable relative paths. The composer verifies each stream against the checker report and verifies the archived member bytes before recording the archive SHA-256. [Proof receipt](minima-evidence.json) · [Original reports and logs](kernel-receipts.zip)
