import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from verify_receipts import digest, sha

here = Path(__file__).resolve().parent
package = here / "package"
archive = package / "kernel-receipts.zip"
evidence = package / "minima-evidence.json"
sources = here.parent / "checked-source.zip"


def rejects(manifest, receipts, expected, *extra):
    result = subprocess.run(
        [sys.executable, "-B", str(here / "verify_receipts.py"), str(manifest),
         str(receipts), str(sources), *extra],
        capture_output=True, text=True,
    )
    if result.returncode == 0 or expected not in result.stderr:
        raise RuntimeError(result.stderr or "Verifier accepted altered inputs")
    print("Correctly rejected: " + expected)


with TemporaryDirectory(dir=here) as work:
    work = Path(work)
    different_candidate = work / "different.ndjson"
    different_candidate.write_bytes(b"different proof")
    rejects(evidence, archive, "Provided export digest differs",
            "--candidate", str(different_candidate))
    manifest = json.loads(evidence.read_bytes())
    check = manifest["checkers"]["con-ron"]
    altered = work / "altered.zip"
    with ZipFile(archive) as source, ZipFile(altered, "w") as destination:
        for name in source.namelist():
            raw = source.read(name)
            if name == check["receipt"]:
                report = json.loads(raw)
                report["checks"]["con-ron"]["command"][2] = "--jobs=1"
                raw = json.dumps(report).encode()
                manifest["artifact_sha256"][name] = check["sha256"] = sha(raw)
            destination.writestr(name, raw)
    manifest["kernel_receipts_zip_sha256"] = digest(altered)
    altered_manifest = work / "receipt.json"
    altered_manifest.write_text(json.dumps(manifest), encoding="utf-8")
    rejects(altered_manifest, altered, "Wrong checker outcome or arguments: con-ron")
