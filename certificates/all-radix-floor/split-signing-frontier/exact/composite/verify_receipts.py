"""Verify the exact mixed-worker FrontierSet.exactFrontier composite."""
import argparse
from hashlib import file_digest, sha256
import json
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
AXIOMS={"propext","Classical.choice","Quot.sound"}
CHECKERS={
    "leanchecker":("leanchecker","--silent","--from-export","/input/proof.ndjson"),
    "leanchecker-paranoid":("leanchecker-paranoid","--silent","--from-export","/input/proof.ndjson"),
    "lean4lean":("lean4lean","--import","/input/proof.ndjson"),
    "nanoda":("nanoda_bin","/input/nanoda.json"),
    "con-leche":("con-leche","--verified","--jobs=1","/input/proof.ndjson"),
    "con-ron":("con-ron","--verified","--jobs=2","/input/proof.ndjson"),
}


CANDIDATE="482f3d5c7e20e4d45827b7c0938489405e7cac5ca3649d3aa98f082d2ed2d3e6"
SOURCE_ARCHIVE="3070dab672ff8493ec7c8b8b44c4dee76b75bb249eba6a698613dc610b375bfa"
RUNNER="4cd10bc387afe9329086056296b63b1dfd11802f4649692ed81c03e95c512e20"
AFFINITY={"leanchecker":[8],"leanchecker-paranoid":[9],"lean4lean":[10],
          "nanoda":[11],"con-leche":[14],"con-ron":[20,21]}
SCOPE="composite standalone release checks: five one-worker runs and verified two-worker con-ron"


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream,"sha256").hexdigest()


def sha(value):
    return sha256(value).hexdigest()


def assure(predicate,message):
    if not predicate:
        raise ValueError(message)


def safe(archive):
    names=archive.namelist()
    assure(len(names)==len(set(names)),"Duplicate archive member")
    for name in names:
        p=PurePosixPath(name)
        assure(not p.is_absolute() and ".." not in p.parts and "\\" not in name,
               f"Unsafe archive path {name}")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence",type=Path)
    p.add_argument("receipts",type=Path)
    p.add_argument("sources",type=Path)
    p.add_argument("--candidate",type=Path)
    p.add_argument("--baseline",type=Path)
    a=p.parse_args()
    e=json.loads(a.evidence.read_text())
    assure(e["theorem"]=="FrontierSet.exactFrontier" and e["result"]=="pass","Wrong target/result")
    assure(e["scope"]==SCOPE and e["candidate_sha256"]==CANDIDATE and
           e["candidate_bytes"]==84116787 and digest(a.sources)==SOURCE_ARCHIVE,
           "Wrong composite scope, exact candidate or source archive")
    assure(set(e["checkers"])==set(CHECKERS),"Wrong kernel set")
    assure(set(e["axioms"])==AXIOMS,"Wrong axiom set")
    assure(digest(a.receipts)==e["kernel_receipts_zip_sha256"],"Receipt archive digest mismatch")
    with ZipFile(a.sources) as sources, ZipFile(a.receipts) as receipts:
        safe(sources)
        safe(receipts)
        assure(set(receipts.namelist())==set(e["artifact_sha256"]),"Unexpected receipt member list")
        for name,expected in e["artifact_sha256"].items():
            assure(sha(receipts.read(name))==expected,"Wrong digest for "+name)
        manifest_raw=sources.read("source-bundle/sources.json")
        manifest=json.loads(manifest_raw)
        assure(manifest["theorem"]==e["theorem"],"Wrong source theorem")
        assure(sha(manifest_raw)==e["source_manifest_sha256"],"Source manifest digest mismatch")
        for module,meta in manifest["modules"].items():
            assure(sha(sources.read("source-bundle/"+meta["path"]))==meta["sha256"],
                   "Source module digest mismatch: "+module)
        # Use locally distributed release pins when present. In the portable
        # source ZIP they are also available as the preserved reference set.
        pin_bytes=sources.read("pins.json")
        if (HERE/"pins.json").is_file():
            assure(pin_bytes==(HERE/"pins.json").read_bytes(),"Release pins do not match")
        pins=json.loads(pin_bytes)
        audit_raw=receipts.read("audit.json")
        audit=json.loads(audit_raw)
        assure(sha(audit_raw)==e["dependency_audit_sha256"],"Dependency audit digest mismatch")
        for field in ("theorem","candidate_sha256","candidate_bytes","baseline_sha256","source_manifest_sha256"):
            assure(audit[field]==e[field],"Audit mismatch: "+field)
        assure(audit["result"]=="pass" and set(audit["axioms"])==AXIOMS,"Audit did not pass")
        assure(audit["mathlib"]==pins["mathlib"] and audit["protocol"]==pins["protocol"],
               "Audit protocol pins mismatch")
        assure(audit["baseline_imports"]==manifest["foundation_imports"],"Audit import closure mismatch")
        assure(e["candidate_sha256"]==receipts.read("candidate.sha256").decode().split()[0],
               "Candidate receipt mismatch")
        for name,argv in CHECKERS.items():
            item=e["checkers"][name]
            raw=receipts.read(item["receipt"])
            dirname=PurePosixPath(item["receipt"]).parent
            report=json.loads(raw)
            check=report["checks"][name]
            assure(sha(raw)==item["sha256"],"Wrong report hash: "+name)
            assure(report["result"]=="pass" and report["selected_checkers"]==[name] and
                   set(report["checks"])=={name} and report["candidate_sha256"]==e["candidate_sha256"] and
                   report["candidate_bytes"]==e["candidate_bytes"] and
                   report["source_sha256"]==manifest["modules"]["ExactFrontier"]["sha256"] and
                   report["runner_sha256"]==RUNNER==sha(sources.read("standalone_kernels.py")),
                   "Incorrect selected run: "+name)
            assure(report["protocol_revision_for_cli"]==pins["protocol"] and
                   report["lean_release_archive_sha256"]==pins["lean_release_archive"] and
                   report["binary_sha256"]=={tool:pins["binaries"][tool] for tool in ("lean",argv[0])} and
                   pins["lean_commit"] in report["toolchain_id"],"Checker binary mismatch: "+name)
            limits=report["limits"]
            workers=len(AFFINITY[name])
            config={"use_stdin":False,"export_file_path":"/input/proof.ndjson",
                    "permitted_axioms":["propext","Classical.choice","Quot.sound"],
                    "unpermitted_axiom_hard_error":True,"num_threads":workers,
                    "nat_extension":True,"string_extension":True}
            assure(report["nanoda_config_sha256"]==sha(json.dumps(
                       config,sort_keys=True,separators=(",",":")).encode()) and
                   report["allowed_axioms"]==config["permitted_axioms"] and
                   limits["workers"]==workers and limits["cpu_affinity"]==AFFINITY[name] and
                   item["affinity"]==AFFINITY[name] and item["workers"]==workers and
                   limits["wall_seconds"]==7200 and limits["log_bytes_per_stream"]==32768 and
                   limits["filesystem"]=="read-only toolchain, proof and system libraries, private tmpfs" and
                   limits["network"]=="private network namespace" and
                   0 <= check["elapsed_seconds"] == item["elapsed_seconds"] <= 7200,
                   "Wrong isolation, execution limits or timing: "+name)
            assure(report["toolchain_probe"]["command"]==["/opt/lean/bin/lean","--version"],
                   "Wrong version probe: "+name)
            assure(check["command"]==["/opt/lean/bin/"+argv[0],*argv[1:]] and
                   check["exit_code"]==0 and "error" not in check and
                   report["limits"]["virtual_address_space_bytes"]==24*1024**3,
                   "Wrong checker outcome or arguments: "+name)
            for row in (report["toolchain_probe"],check):
                assure(row["exit_code"]==0 and "error" not in row,"Checker/probe failed: "+name)
                log_prefix = "lean-version" if row is report["toolchain_probe"] else name
                for kind in ("stdout","stderr"):
                    info=row[kind]
                    assure(info["file"]==f"{log_prefix}.{kind}",
                           "Wrong log member name: "+name)
                    data=receipts.read(str(dirname/info["file"]))
                    assure(len(data)<=32768 and len(data)==info["bytes"] and sha(data)==info["sha256"],
                           f"Wrong {kind} hash: {name}")
    for field,path in (("candidate_sha256",a.candidate),("baseline_sha256",a.baseline)):
        if path is not None:
            assure(digest(path)==e[field],f"Provided export digest differs: {path}")
    print("Verified six composite kernel receipts (verified two-worker con-ron) and pinned source closure.")


if __name__=="__main__":
    main()
