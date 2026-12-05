"""Compare every Octopus cutoff queried by the PORS proof with the pinned PMF."""
import contextlib
from functools import cache
import io
import math
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "pors"))
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
import audit
from octopus_pmf import interleave_cost_table


@cache
def upstream_table(t, k):
    return dict(interleave_cost_table(t, k))


exact_attempts = audit.mean_attempt
checked = {}


def checked_attempts(t, k, cutoff):
    value = exact_attempts(t,k,cutoff)
    table = upstream_table(t,k)
    allowed = [m for m in table if m <= cutoff]
    if allowed:
        approx = math.ceil(2.0 ** table[max(allowed)])
        assert value == approx or min(value,approx) > audit.W, (t,k,cutoff,value,approx)
    else:
        assert value > audit.W
    checked[t,k,cutoff] = value
    return value


if __name__ == "__main__":
    audit.mean_attempt = checked_attempts
    for (logq,model),(target,*_) in audit.RECORDS.items():
        if model == "free":
            continue
        with contextlib.redirect_stdout(io.StringIO()):
            audit.verify_witness(logq,model)
            assert not audit.audit(logq,model,target)
    for logq, record in audit.SINGLE_TREE.items():
        with contextlib.redirect_stdout(io.StringIO()):
            audit.verify_witness(logq, "full", record)
            assert not audit.audit(logq, "full", record[0], layers=1)
    print("Checked",len(checked),"distinct cutoffs on",upstream_table.cache_info().misses,"PORS trees.")
