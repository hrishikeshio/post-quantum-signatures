"""Verify the FORS+C and PORS+FP byte-floor tables with Python 3.10+."""

from fors import audit_fors as fors
from pors import audit as pors


# Each pair contains the minimum over all positive d, then over d >= 2.
FORS_FLOORS = {
    (16, "full", "fixed"): (3092, 3144),
    (16, "full", "extended"): (3044, 3080),
    (16, "floor", "fixed"): (3060, 3080),
    (16, "floor", "extended"): (3028, 3048),
    (20, "full", "fixed"): (3272, 3272),
    (20, "full", "extended"): (3256, 3256),
    (20, "floor", "fixed"): (3208, 3208),
    (20, "floor", "extended"): (3192, 3192),
}


def check_fors_witness(row, logq, model, grind):
    assert row.h % row.d == 0 and 1 <= row.d <= row.h
    assert row.a >= 1 and row.k >= 2 and row.z >= row.a
    assert 0 <= row.target <= (row.w - 1) * row.l
    if model == "floor":
        assert row.w**row.l <= fors.CAPACITY < row.w ** (row.l + 1)
    else:
        assert row.w**row.l >= fors.CAPACITY
        if model == "ceiling":
            assert row.w ** (row.l - 1) < fors.CAPACITY
    if grind == "fixed":
        assert row.z == row.a
    assert fors.precise_required_z(1 << logq, row.h, row.k, row.a) <= row.z

    u = row.h // row.d
    fts_nodes = (row.k - 1) * (row.a + 1)
    deficit = (row.w - 1) * row.l - row.target
    accepted = fors.choose_count(row.w, row.l, deficit)
    assert accepted > 0
    attempts = fors.ceildiv(row.w**row.l, accepted)
    tree_hashes = row.d * ((1 << u) * (row.l * row.w + 2) - 1 + attempts)
    fors_hashes = (row.k - 1) * (3 * (1 << row.a) - 1) + 1 + 2 * (1 << row.z)
    assert tree_hashes + fors_hashes == row.signing <= fors.CAP
    assert 2 + row.h + fts_nodes + row.d * (deficit + 2) == row.verification <= 450
    assert 32 + 4 * row.d + 16 * (fts_nodes + row.h + row.d * row.l) == row.size


def verify_fors():
    for logq, chain_rule in ((16, "full"), (16, "floor"), (20, "full"), (20, "floor")):
        thresholds = [
            n
            for (q, rule, _), pair in FORS_FLOORS.items()
            if (q, rule) == (logq, chain_rule)
            for n in pair
        ]
        # audit() includes exactly the potentially feasible witnesses strictly below B.
        bound = max(thresholds) + 1
        _, survivors = fors.audit(1 << logq, bound, floor_chains=chain_rule == "floor")
        models = ("full", "ceiling") if chain_rule == "full" else ("floor",)
        for model in models:
            for grind in ("fixed", "extended"):
                expected = FORS_FLOORS[logq, chain_rule, grind]
                valid = [
                    r
                    for r in survivors
                    if (grind == "extended" or r.z == r.a)
                    and (model != "ceiling" or r.w ** (r.l - 1) < fors.CAPACITY)
                ]
                for min_d, nbytes in zip((1, 2), expected):
                    subset = [r for r in valid if r.d >= min_d]
                    assert subset, (logq, model, grind, min_d, "missing witness")
                    witness = min(subset)
                    assert witness.size == nbytes, (logq, model, grind, min_d, witness)
                    check_fors_witness(witness, logq, model, grind)
                    print(
                        f"FORS+C q=2^{logq} {model} {grind} d>={min_d} | {witness}",
                        flush=True,
                    )


def verify_pors():
    for (logq, model), (size, params, *_work) in pors.RECORDS.items():
        pors.verify_witness(logq, model)
        unresolved = pors.audit(logq, model, size)
        assert not unresolved, (logq, model, unresolved)
        # The witness belongs to both layer-count domains. The strict lower
        # bound covered all d >= 1, so each reported minimum holds for d >= 2.
        assert params[1] >= 2


def verify_single_tree():
    for logq, record in pors.SINGLE_TREE.items():
        size, params, *_ = record
        assert params[1] == 1
        pors.verify_witness(logq, "full", record)
        smaller_pors = pors.audit(logq, "full", size, layers=1)
        assert not smaller_pors, (logq, "single-tree PORS+FP", smaller_pors)
        # Extra forced-zero bits may help FORS+C. Charge their actual 2*2^z
        # grinding cost and exclude even this larger domain at the same size.
        _, smaller_fors = fors.audit(1 << logq, size, extra_grind=True, layers=1)
        assert not smaller_fors, (logq, "single-tree FORS+C", smaller_fors)
        print(f"Exact single-tree full-word minimum at 2^{logq} queries | {size} bytes", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O so that all assertions run.")
    verify_fors()
    verify_pors()
    verify_single_tree()
    print("Verified all FORS+C and PORS+FP models, query budgets, and layer ranges.")
