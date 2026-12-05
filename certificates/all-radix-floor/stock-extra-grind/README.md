# Extra grinding in the stock FORS model

**Hrishikesh Huilgolkar (@hrishikeshio)**

`StockExtraGrind.exists_sign_iff` proves, for all natural parameters and budgets, that some `z ≥ a` meets the signer budget exactly when `z = a` meets it. The only varying term in the signer expression is `2 · 2^z`, which is monotone.

`StockExtraGrind.rawFors_iff` lifts this to equality of feasible signature-byte sets for every query exponent and both layer settings. The vanilla risk averages `(1-(1-2^(-a))^r)^k` over the stock count of matching hypertree leaves. That expression, raw verifier work and size have no `z` parameter. Feasibility keeps all positive `k` including `k = 1`, every integer radix at least 2 with full-word capacity, and the existing nonempty digit-layer condition.

`StockExtraGrind.results` transfers the existing minima under at most 10,000,000 signing hashes and 450 raw verifier hashes.

| Feasible family and layer setting | q = 2^16 | q = 2^20 |
| --- | ---: | ---: |
| PORS+FP or stock FORS+C, any positive number of layers | 2,792 B | 3,000 B |
| PORS+FP or stock FORS+C, exactly one layer | 2,980 B | 3,764 B |
| Stock FORS+C only, exactly one layer | — | 4,084 B |

These are size minima under the stock vanilla predicate and the two hash caps. The pinned Sage tuner fixes `z=a`. Allowing additional grinding is an extension. In the deployment analysis the risk itself varies with `z`. [Stock dispatcher and cost](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L837-L856)

## Replay

Build the pinned imported modules with the export step of the sibling certificate. Its output contains the required compiled modules. [Stock joint minima and replay](../stock-joint-transfer/README.md)

```bash
bash replay.sh /path/to/output /path/to/lean-release /path/to/mathlib /path/to/stock-joint-output
```

The wrapper checks the Mathlib commit and Lean release, then compiles this module with `--trust=0` and one worker. A fifth argument can supply the directory for older compiled dependencies if stored separately. The recorded check lists the source and compiler digests, the imported object digest and the axioms for all three results. The six standalone checkers apply to the fixed-grinding theorem in the sibling certificate. [Extra-grinding module check](lean.log)
