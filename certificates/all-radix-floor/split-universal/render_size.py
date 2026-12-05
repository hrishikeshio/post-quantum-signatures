"""Read-only measurement of the pinned renderer against the verified full export."""
import collections
import hashlib
import json
from pathlib import Path
import sys

from full_lean import export

TARGET = "MixedSignature.results"

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def main():
    out=Path(sys.argv[1])
    candidate=out/"candidate.ndjson"
    baseline=out/"baseline.ndjson"
    receipt=json.loads((out/"audit.json").read_text())
    assert receipt["result"]=="pass" and receipt["theorem"]==TARGET
    assert receipt["candidate_sha256"]==digest(candidate)
    assert receipt["baseline_sha256"]==digest(baseline)
    env=export.Export.read(candidate)
    trusted=export.compare_baseline(env,export.Export.read(baseline))
    limit=export.MAX_STATEMENT
    try:
        rendered=export.semantics(env,TARGET,trusted)
        passed=True
        reason=None
    except ValueError as err:
        if "exceed 32768-byte pilot limit" not in str(err):
            raise
        passed=False
        reason=str(err)
        # Diagnostic measurement only. The first call applies the actual policy limit.
        export.MAX_STATEMENT=4*1024*1024
        rendered=export.semantics(env,TARGET,trusted)
    statement,_,_,identity=rendered
    definitions=identity["definitions"]
    print(json.dumps({
        "theorem":TARGET,
        "candidate_sha256":receipt["candidate_sha256"],
        "baseline_sha256":receipt["baseline_sha256"],
        "canonical_statement_bytes":len(statement.encode("utf-8")),
        "theorem_line_bytes":len(statement.splitlines()[0].encode("utf-8")),
        "new_semantic_declarations":len(definitions),
        "new_semantic_kinds":dict(collections.Counter(d["kind"] for d in definitions)),
        "statement_limit":limit,
        "passed_pinned_limit":passed,
        "pinned_reason":reason,
        "largest_lines":sorted(
            ({"bytes":len(line.encode("utf-8")),"prefix":line[:135]} for line in statement.splitlines()),
            key=lambda row:row["bytes"],reverse=True,
        )[:12],
        "scope":"Exact standalone export with no credited research dependencies in the trusted baseline"
    },indent=2))

if __name__=="__main__":
    main()
