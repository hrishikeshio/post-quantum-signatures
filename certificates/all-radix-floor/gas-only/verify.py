"""Replay the complete Lean theorem in the six pinned serialized kernels.

Run on Linux with Docker and the immutable pnp.fun verifier checkout.
The exported proof is also audited against a freshly generated Mathlib
baseline. The report describes a standalone research proof replay.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

PROTOCOL = "5c34c5d6d50e8e4da0932cbbf3d692315ea662f7"
THEOREM = "GasOnlyBytes.results"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("protocol", type=Path)
    parser.add_argument("--source", type=Path, default=Path(__file__).with_name("GasOnlyMinima.lean"))
    parser.add_argument("--output", type=Path)
    parser.add_argument("--kernel-memory-gib", type=int, choices=(4, 8, 12, 16, 24), default=4,
                        help="Docker memory allowance for compilation, baseline generation and every kernel")
    parser.add_argument("--con-ron-jobs", type=int, choices=(1, 2, 4, 8, 12), default=2,
                        help="CPU allocation and checked-record workers for the standalone con-ron replay")
    parser.add_argument("--theorem", choices=(THEOREM,), default=THEOREM)
    args = parser.parse_args()
    protocol = args.protocol.resolve()
    revision = subprocess.check_output(["git", "-C", protocol, "rev-parse", "HEAD"], text=True).strip()
    if revision != PROTOCOL:
        raise ValueError(f"Expected verifier revision {PROTOCOL}, got {revision}")
    sys.path.insert(0, str(protocol / "scripts"))
    import verify_full_lean as checker
    from full_lean.export import Export, audit, qualified

    if args.kernel_memory_gib != 4 or args.con_ron_jobs != 2:
        original_command = checker.docker_command

        def standalone_command(directory, image, name, command, writable, trusted_code):
            argv = original_command(directory, image, name, command, writable, trusted_code)
            for flag in ("--memory", "--memory-swap"):
                position = argv.index(flag + "=4g")
                argv[position] = f"{flag}={args.kernel_memory_gib}g"
            if command[0] == "/opt/lean/bin/con-ron":
                argv[argv.index("--cpus=2")] = f"--cpus={args.con_ron_jobs}"
            return argv

        checker.docker_command = standalone_command

    pinned_run = checker.run_container
    def serial(directory, image, command, *extra, **kwargs):
        if command[0] == "/opt/lean/bin/con-leche":
            command = [command[0], "--verified", "--jobs=1", *command[1:]]
        elif command[0] == "/opt/lean/bin/con-ron":
            command = [command[0], "--verified", f"--jobs={args.con_ron_jobs}", *command[1:]]
        return pinned_run(directory, image, command, *extra, **kwargs)
    checker.run_container = serial

    image = os.environ.get("TRUSTED_LEAN_IMAGE") or subprocess.check_output(
        ["docker", "image", "inspect", "open-math-full-lean", "--format", "{{.Id}}"], text=True
    ).strip()
    if image != "sha256:f6649dca4f5a6ff2980bdfa2780b4b47fc6512c2bf1fb34980bda67a283eb44d":
        raise ValueError("Unexpected proof-checker image digest")
    source = args.source.read_bytes()
    imports = ["Init"] + [line[7:].strip() for line in source.decode().splitlines()
                          if line.startswith("import ") and line != "import Init"]
    targets = [args.theorem] + checker.PRIMITIVES + checker.ALLOWED_AXIOMS
    elapsed = time.monotonic()
    deadline = elapsed + 7200
    with tempfile.TemporaryDirectory(prefix="sphincs-math-replay-") as temporary:
        work = Path(temporary)
        inputs = work / "source"
        inputs.mkdir(mode=0o755)
        checker.write_input(inputs, "Candidate.lean", source)
        command = ("cd /opt/full-lean\n"
                   "lake env lean -j1 --root=/input --trust=0 -DmaxHeartbeats=2000000 "
                   "-o /workspace/Candidate.olean /input/Candidate.lean >&2\n"
                   "lake env sh -eu -c 'export LEAN_PATH=\"/workspace:$LEAN_PATH\"; "
                   "exec /opt/lean/bin/leanexport Candidate -- " + " ".join(targets) + "'\n")
        proof = work / "proof.ndjson"
        print("Compiling and exporting the complete theorem", file=sys.stderr, flush=True)
        checker.run_container(inputs, image, ["sh","-eu","-c",command], proof, deadline,
                              checker.MAX_EXPORT, writable=True)
        print("Checking the serialized proof in six independent kernels", file=sys.stderr, flush=True)
        checker.verify_kernels(proof, image, work, deadline)
        trusted = work / "baseline-input"
        trusted.mkdir(mode=0o755)
        checker.link_readonly(proof, trusted / "candidate.ndjson")
        plan = {"imports": sorted(set(imports)), "exports": ["/input/candidate.ndjson"]}
        checker.write_input(trusted, "baseline-plan.json", checker.stable_json(plan).encode())
        baseline = work / "baseline.ndjson"
        print("Checking reachable declarations and axioms against the pinned baseline", file=sys.stderr, flush=True)
        checker.run_container(trusted, image, ["sh","-eu","-c",
            "cd /opt/full-lean; exec lake env lean --run /trusted/full_lean/ExportBaseline.lean /input/baseline-plan.json"],
            baseline, deadline, checker.MAX_EXPORT, trusted_code=True)
        official = Export.read(baseline)
        if any(qualified(n) not in official.constants for n in checker.PRIMITIVES + checker.ALLOWED_AXIOMS):
            raise ValueError("Missing pinned primitive or axiom in the baseline")
        _, reachable, axioms = audit(Export.read(proof), official, args.theorem, checker.ALLOWED_AXIOMS)
        result = dict(result="pass", scope="standalone mathematical proof replay", theorem=args.theorem,
                      protocol=revision, lean=checker.LEAN_COMMIT, mathlib=checker.MATHLIB_COMMIT,
                      image=image, verified_con_leche_jobs=1, compile_threads=1, compile_memory_gib=args.kernel_memory_gib, source_sha256=sha256(source).hexdigest(),
                      export_sha256=sha256(proof.read_bytes()).hexdigest(),
                      export_bytes=proof.stat().st_size, baseline_sha256=sha256(baseline.read_bytes()).hexdigest(),
                      docker_memory_gib_per_stage=args.kernel_memory_gib, con_ron_jobs=args.con_ron_jobs,
                      axioms=axioms, reachable_declarations=len(reachable), kernels=checker.CHECKERS,
                      elapsed_seconds=round(time.monotonic()-elapsed, 1))
    text = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(text, encoding="utf-8", newline="\n")
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
