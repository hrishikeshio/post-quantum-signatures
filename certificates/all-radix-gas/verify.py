"""Reproduce the complete PORS and FORS integer gas audits."""
import json
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run the integer proofs with Python assertions enabled")
checks=[(root/"pors/min_gas.py", [], root/"pors/results.json")]
for p in (16,20):
    for d in (1,2):
        suffix="-hypertree" if d==2 else ""
        report=root/f"fors/q{p}{suffix}.json"
        ceiling=json.loads(report.read_bytes())["gas_ceiling"]
        checks.append((root/"fors/gas.py",[str(p),"--min-layers",str(d),"--ceiling",str(ceiling)],report))
for script,args,expected in checks:
    result=subprocess.check_output([sys.executable,"-B",str(script),*args],cwd=root)
    if json.loads(result)!=json.loads(expected.read_bytes()):
        raise ValueError(f"Different result for {expected.relative_to(root)}")
    print(f"Verified {expected.relative_to(root)}",flush=True)
