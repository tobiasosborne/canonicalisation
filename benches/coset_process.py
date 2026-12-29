"""Time canon-coset and canon-check on a folder of action-v1 files (Linux).

`cargo bench --bench coset -- --write FOLDER` creates suitable files. Each
sample is a new process, so its time includes startup, reading and writing.
"""

import argparse
import csv
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def run(command: list) -> tuple[bytes, int, int]:
    """Return the output, wall time in microseconds and peak memory in KiB."""
    start = time.perf_counter_ns()
    done = subprocess.run(["/usr/bin/time", "-f", "%M", *command], capture_output=True, check=True)
    wall = (time.perf_counter_ns() - start) // 1000
    return done.stdout, wall, int(done.stderr.split()[-1])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("actions", type=Path, nargs="+")
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--nodes", type=int, default=1_000_000)
    args = parser.parse_args()
    producer, checker = args.producer.resolve(), args.checker.resolve()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "proof_bytes", "nodes", "sample", "stage", "wall_us", "max_rss_kib"])
    with tempfile.TemporaryDirectory(prefix="canon-coset-") as work:
        path = Path(work) / "proof.coset"
        for action in args.actions:
            for sample in range(1, args.samples + 1):
                proof, *produced = run([producer, action, str(args.nodes)])
                path.write_bytes(proof)
                verdict, *checked = run([checker, action, path])
                if not verdict.startswith(b"verified "):
                    raise RuntimeError(f"{action}: {verdict!r}")
                nodes = int(proof.split(b"\nsearch ")[1].split()[0])
                for stage, result in [("produce", produced), ("replay", checked)]:
                    writer.writerow([action.stem, len(proof), nodes, sample, stage, *result])
                sys.stdout.flush()


if __name__ == "__main__":
    main()
