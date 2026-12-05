#!/usr/bin/env python3
"""Standalone offline replay of trusted local Lean exports using release kernels."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import selectors
import shutil
import signal
import subprocess
import tempfile
import time


VERIFIER = "5c34c5d6d50e8e4da0932cbbf3d692315ea662f7"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ARCHIVE_SHA256 = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MAX_EXPORT = 256 * 1024 * 1024
MAX_LOG = 32768
TOOLCHAIN = Path("/mnt/d/CodexTaskCache/ethtosolve-20261205/lean-fallback/toolchain")
PROOF = "/input/proof.ndjson"
KERNELS = (
    ("leanchecker", "leanchecker", "--silent", "--from-export", PROOF),
    ("leanchecker-paranoid", "leanchecker-paranoid", "--silent", "--from-export", PROOF),
    ("lean4lean", "lean4lean", "--import", PROOF),
    ("nanoda", "nanoda_bin", "/input/nanoda.json"),
    ("con-leche", "con-leche", "--verified", "--jobs=2", PROOF),
    ("con-ron", "con-ron", "--verified", "--jobs=2", PROOF),
)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def sandbox(toolchain, inputs):
    launcher = shutil.which("bwrap")
    if launcher is None:
        raise ValueError("bubblewrap is required for network and filesystem isolation")
    argv = [launcher, "--unshare-all", "--die-with-parent", "--cap-drop", "ALL",
            "--clearenv", "--setenv", "PATH", "/opt/lean/bin:/usr/bin",
            "--setenv", "HOME", "/tmp", "--setenv", "LEAN_ABORT_ON_PANIC", "1",
            "--setenv", "LANG", "C", "--setenv", "RAYON_NUM_THREADS", "2",
            "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp",
            "--ro-bind", str(toolchain), "/opt/lean", "--ro-bind", str(inputs), "/input",
            "--chdir", "/input"]
    for path in ("/usr", "/lib", "/lib64"):
        if Path(path).exists():
            argv.extend(("--ro-bind", path, path))
    return argv + ["--"]


def run_step(command, prefix, deadline, output, name, cpus, address_space):
    paths = {label: output / f"{name}.{label}" for label in ("stdout", "stderr")}
    start = time.monotonic()

    def resources():
        os.sched_setaffinity(0, cpus)
        resource.setrlimit(resource.RLIMIT_AS, (address_space, address_space))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_NOFILE, (1024, 1024))
        resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_EXPORT, MAX_EXPORT))

    record = {"command": command, "exit_code": None}
    try:
        with paths["stdout"].open("xb") as out, paths["stderr"].open("xb") as err:
            if start >= deadline:
                raise TimeoutError("total replay deadline expired")
            child = subprocess.Popen(prefix + command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                     start_new_session=True, preexec_fn=resources)
            try:
                with selectors.DefaultSelector() as selector:
                    selector.register(child.stdout, selectors.EVENT_READ, out)
                    selector.register(child.stderr, selectors.EVENT_READ, err)
                    while selector.get_map():
                        left = deadline - time.monotonic()
                        if left <= 0:
                            raise TimeoutError("total replay deadline expired")
                        for event, _ in selector.select(min(0.1, left)):
                            stream, destination = event.fileobj, event.data
                            piece = os.read(stream.fileno(), 65536)
                            if not piece:
                                selector.unregister(stream)
                                continue
                            room = MAX_LOG - destination.tell()
                            destination.write(piece[:room])
                            if len(piece) > room:
                                raise ValueError(f"{destination.name} exceeded {MAX_LOG} bytes")
                child.wait(timeout=max(0.01, deadline - time.monotonic()))
            finally:
                if child.poll() is None:
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    child.wait(timeout=5)
                child.stdout.close()
                child.stderr.close()
                record["exit_code"] = child.returncode
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        record["error"] = str(error)
    record["elapsed_seconds"] = round(time.monotonic() - start, 3)
    for label, path in paths.items():
        if path.exists():
            record[label] = {"file": path.name, "bytes": path.stat().st_size, "sha256": digest(path)}
    return record


def succeeded(record):
    return record["exit_code"] == 0 and "error" not in record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path, help="serialized .ndjson proof")
    parser.add_argument("output", type=Path, help="new directory for bounded logs and report")
    parser.add_argument("--candidate-sha256", required=True, help="expected SHA-256 of the exact export")
    parser.add_argument("--source", type=Path, help="optional separate source file used to build the export")
    parser.add_argument("--toolchain", type=Path, default=TOOLCHAIN)
    parser.add_argument("--timeout", type=int, default=1100, help="total wall-clock seconds, 1 to 7200")
    parser.add_argument("--address-space-gib", type=int, choices=(4, 8, 12, 16, 24), default=12)
    parser.add_argument("--only", choices=tuple(name for name, *_ in KERNELS),
                        help="run a single kernel on the same digest-bound export")
    parser.add_argument("--con-workers", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    Path("/proc/self/coredump_filter").write_text("0\n", encoding="ascii")
    if not 1 <= args.timeout <= 7200:
        parser.error("--timeout must be from 1 to 7200 seconds")
    candidate = args.candidate.resolve(strict=True)
    if not candidate.is_file() or not 0 < candidate.stat().st_size <= MAX_EXPORT:
        parser.error("export must be a nonempty regular file of at most 256 MiB")
    toolchain = args.toolchain.resolve(strict=True)
    cpus = set(sorted(os.sched_getaffinity(0))[:2])
    address_space = args.address_space_gib * 1024**3
    deadline = time.monotonic() + args.timeout
    selected = [spec for spec in KERNELS if args.only is None or spec[0] == args.only]
    binaries = ["lean"] + [program for _, program, *_ in selected]
    report = {
        "result": "fail",
        "scope": ("standalone single-kernel replay of an existing serialized proof" if args.only else
                  "standalone six-kernel replay of an existing serialized proof"),
        "protocol_revision_for_cli": VERIFIER,
        "lean_release_archive_sha256": ARCHIVE_SHA256,
        "runner_sha256": digest(Path(__file__)),
        "allowed_axioms": ALLOWED_AXIOMS,
        "selected_checkers": [name for name, *_ in selected],
        "binary_sha256": {name: digest(toolchain / "bin" / name) for name in binaries},
        "limits": {"wall_seconds": args.timeout, "virtual_address_space_bytes": address_space,
                   "cpu_affinity": sorted(cpus), "log_bytes_per_stream": MAX_LOG,
                   "filesystem": "read-only toolchain, proof and system libraries, private tmpfs",
                   "network": "private network namespace"},
        "checks": {},
    }
    if args.source is not None:
        report["source_sha256"] = digest(args.source)
    with tempfile.TemporaryDirectory(prefix="standalone-lean-kernels-") as tmp:
        data = Path(tmp)
        proof = data / "proof.ndjson"
        with candidate.open("rb") as incoming, proof.open("xb") as outgoing:
            for chunk in iter(lambda: incoming.read(1024 * 1024), b""):
                if outgoing.tell() + len(chunk) > MAX_EXPORT:
                    parser.error("export exceeds size bound")
                outgoing.write(chunk)
        report["candidate_bytes"] = proof.stat().st_size
        report["candidate_sha256"] = digest(proof)
        if report["candidate_sha256"] != args.candidate_sha256.lower():
            parser.error("candidate SHA-256 mismatch")
        config = data / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": False, "export_file_path": PROOF, "permitted_axioms": ALLOWED_AXIOMS,
            "unpermitted_axiom_hard_error": True, "num_threads": 1, "nat_extension": True,
            "string_extension": True,
        }, sort_keys=True, separators=(",", ":")), encoding="utf8")
        report["nanoda_config_sha256"] = digest(config)
        args.output.mkdir(parents=True)
        launcher = sandbox(toolchain, data)
        version = run_step(["/opt/lean/bin/lean", "--version"], launcher,
                           deadline, args.output, "lean-version", cpus, address_space)
        report["toolchain_probe"] = version
        toolchain_id = (args.output / version["stdout"]["file"]).read_text(encoding="utf8").strip()
        report["toolchain_id"] = toolchain_id
        if succeeded(version) and "version 4.36.0" in toolchain_id and LEAN_COMMIT in toolchain_id:
            for name, program, *arguments in selected:
                arguments = [f"--jobs={args.con_workers}" if arg.startswith("--jobs=") else arg
                             for arg in arguments]
                result = run_step([f"/opt/lean/bin/{program}", *arguments], launcher,
                                  deadline, args.output, name, cpus, address_space)
                report["checks"][name] = result
                print(f"{name}: exit={result['exit_code']} ({result['elapsed_seconds']:.3f}s)", flush=True)
                if time.monotonic() >= deadline:
                    break
        if len(report["checks"]) == len(selected) and all(map(succeeded, report["checks"].values())):
            report["result"] = "pass"
        (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")
    return 0 if report["result"] == "pass" else 1


if __name__ == "__main__":
    raise SystemExit(main())
