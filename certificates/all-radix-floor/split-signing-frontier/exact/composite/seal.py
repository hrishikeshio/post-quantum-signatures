"""Gather exact local replay artifacts into a separate, exclusively created directory."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile, ZIP_DEFLATED

from verify_receipts import AFFINITY, SCOPE, digest, sha


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("sources", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    run, output = args.run, args.output
    audit = json.loads((run / "audit.json").read_bytes())
    keys = ("theorem", "candidate_sha256", "candidate_bytes", "baseline_sha256",
            "source_manifest_sha256", "axioms")
    evidence = {key: audit[key] for key in keys}
    members = {name: run / name for name in
               ("audit.json", "baseline-plan.json", "candidate.sha256")}
    checkers = {}
    for name in AFFINITY:
        origin = (run / "con-ron-two-workers" if name == "con-ron"
                  else run / "kernels" / "suite" / name)
        prefix = ("runs/two-worker" if name == "con-ron" else "runs/one-worker") + "/" + name
        report_path = origin / "report.json"
        raw = report_path.read_bytes()
        report = json.loads(raw)
        receipt = prefix + "/report.json"
        members[receipt] = report_path
        check = report["checks"][name]
        checkers[name] = {
            "receipt": receipt,
            "sha256": sha(raw),
            "elapsed_seconds": check["elapsed_seconds"],
            "affinity": report["limits"]["cpu_affinity"],
            "workers": report["limits"]["workers"],
        }
        for stem in (name, "lean-version"):
            for kind in ("stdout", "stderr"):
                file = f"{stem}.{kind}"
                members[f"{prefix}/{file}"] = origin / file
    evidence.update(result="pass", scope=SCOPE, checkers=checkers,
                    dependency_audit_sha256=digest(members["audit.json"]),
                    source_archive_sha256=digest(args.sources),
                    artifact_sha256={name: digest(path) for name, path in members.items()})
    output.mkdir()
    archive = output / "kernel-receipts.zip"
    manifest = output / "minima-evidence.json"
    with ZipFile(archive, "x", ZIP_DEFLATED) as zf:
        for name, path in members.items():
            zf.write(path, name)
    evidence["kernel_receipts_zip_sha256"] = digest(archive)
    manifest.write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("verify_receipts.py")),
                    str(manifest), str(archive), str(args.sources), "--candidate",
                    str(run / "candidate.ndjson"), "--baseline", str(run / "baseline.ndjson")],
                   check=True)


if __name__ == "__main__":
    main()
