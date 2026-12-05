"""Compare the two full pair joins and replay both minimum-size PORS witnesses."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", type=Path, help="write the resulting JSON to this path"
    )
    args = parser.parse_args()
    import search_gas

    independent = runpy.run_path(str(search_gas.CERTS / "split-pors/replay.py"))[
        "replay"
    ]
    evidence = {}
    for q, ceiling in ((16, 2984), (20, 3320)):
        for gas_only in (False, True):
            command = [
                sys.executable,
                "-B",
                str(HERE / "search_gas.py"),
                str(q),
                str(ceiling),
            ]
            if gas_only:
                command.append("--gas-only")
            indexed = json.loads(subprocess.check_output(command))
            direct = json.loads(subprocess.check_output([*command, "--direct"]))
            assert indexed == direct and not indexed["unresolved"]
            winner = indexed["best"]
            check = independent(
                q, winner["k"], winner["a"], winner["layers_by_deficit"]
            )
            keys = ("bytes", "raw", "ops", "signer", "h", "k", "a", "m")
            assert all(winner[key] == check[key] for key in keys)
            assert check["source_gas"] == winner["gas"] <= 189168
            assert check["bytes"] == ceiling and check["raw"] <= 450
            mode = "gas-only" if gas_only else "gas-and-raw"
            evidence[f"{q}-{mode}"] = dict(search=indexed, witness=check)
    result = (json.dumps(evidence, indent=2) + "\n").encode()
    if args.write:
        args.write.write_bytes(result)
    else:
        reference = HERE / "results.json"
        if reference.read_bytes() != result:
            raise SystemExit(
                "Independent computations differed from the recorded results"
            )
        print(
            "Two enumeration joins and independent witness calculations matched all four records."
        )


if __name__ == "__main__":
    main()
