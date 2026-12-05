"""Audit the complete mixed-layer FORS lower bound against a Mathlib-only baseline."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import subprocess

from full_lean.export import Export, audit, qualified
from verify_full_lean import ALLOWED_AXIOMS, PRIMITIVES


TARGET = "SplitForsLower.exclusion"
RESEARCH_STEPS = (
    "SplitForsGeometry.oneStock",
    "SplitForsGeometry.tilted",
    "SplitForsRisk.effective",
    "SplitForsRisk.stock",
    "SplitForsCorners.exclude16",
    "SplitForsCorners.exclude20",
)


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("verifier", type=Path)
    parser.add_argument("sources", type=Path, nargs="+")
    args = parser.parse_args()
    mathlib_modules = {"Init"}
    roots = {path.stem for path in args.sources}
    source_pins = {}
    for path in args.sources:
        if path.name in source_pins:
            raise ValueError(f"Duplicate module {path.stem}")
        source_pins[path.name] = digest(path)
        for line in path.read_text(encoding="utf-8-sig").splitlines():
            if line.startswith("import "):
                for module in line.split()[1:]:
                    if module in ("Init", "Mathlib") or module.startswith("Mathlib."):
                        mathlib_modules.add(module)
                    elif module not in roots:
                        raise ValueError(f"Missing source for {module}, imported by {path.name}")
    candidate_path = args.output / "candidate.ndjson"
    baseline_path = args.output / "baseline.ndjson"
    plan = args.output / "baseline-plan.json"
    plan.write_text(json.dumps({"imports": sorted(mathlib_modules),
                                "exports": [str(candidate_path)]}), encoding="utf-8")
    with baseline_path.open("wb") as output:
        subprocess.run(["lake", "env", "lean", "--run",
                        args.verifier / "lean/full_lean/ExportBaseline.lean", plan],
                       stdout=output, check=True)
    candidate = Export.read(candidate_path)
    baseline = Export.read(baseline_path)
    if not all(qualified(name) in baseline.constants for name in PRIMITIVES + ALLOWED_AXIOMS):
        raise ValueError("The baseline is missing a pinned primitive or allowed axiom")
    trusted, reachable, axioms = audit(candidate, baseline, TARGET, ALLOWED_AXIOMS)
    for name in RESEARCH_STEPS:
        if qualified(name) not in reachable or qualified(name) in trusted:
            raise ValueError(f"Missing or trusted research step: {name}")
    report = {
        "result": "pass",
        "theorem": TARGET,
        "source_sha256": source_pins,
        "export_bytes": candidate_path.stat().st_size,
        "export_sha256": digest(candidate_path),
        "baseline_sha256": digest(baseline_path),
        "reachable_declarations": len(reachable),
        "untrusted_reachable_declarations": len(reachable - trusted.keys()),
        "axioms": axioms,
        "protocol": subprocess.check_output(["git", "-C", args.verifier, "rev-parse", "HEAD"], text=True).strip(),
        "mathlib": subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
        "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
    }
    (args.output / "audit.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2), flush=True)


if __name__ == "__main__":
    main()
