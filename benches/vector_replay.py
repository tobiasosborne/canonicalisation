"""Benchmark validation and replay of a flat single cycle on contracted vectors."""

import argparse
import csv
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from coset_replay import children_cpu


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["slots", "input_bytes", "proof_bytes", "sample", "stage",
                     "wall_us", "cpu_us", "max_rss_kib"])
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)
        rss = path / "rss"
        sizes = [10_000, 100_000, 1_000_000]
        for slots in sizes:
            n = slots // 2
            with (path / f"{n}.tensor").open("w") as file:
                print(f"tensor-v1 types 1 - {n} kinds 1 commuting - 1 0 0 names 0 factors {slots}", file=file)
                for i in range(slots):
                    print(0, (i+1) % slots, file=file)
        for sample in range(22):
            sizes.reverse()
            for slots in sizes:
                n = slots // 2
                tensor = path / f"{n}.tensor"
                proof = path / f"{n}.vector"
                claim = f"vector-v1 {n} - -\n".encode()
                expected = (f"verified - range {slots} (group {slots}! * 2^{n} * {n}!, "
                            f"stabiliser 2^{n} * {n}!)\n").encode()
                for name, command, out in (
                    ("produce", [args.producer, tensor], claim),
                    ("check", [args.checker, tensor, proof], expected),
                ):
                    cpu = children_cpu()
                    start = time.perf_counter_ns()
                    run = subprocess.run(["/usr/bin/time", "-o", rss, "-f", "%M", *command],
                                         capture_output=True, check=True)
                    elapsed = time.perf_counter_ns() - start
                    cost = children_cpu() - cpu
                    if run.stdout != out or run.stderr:
                        raise RuntimeError(f"changed certificate or answer {run!r}")
                    if name == "produce":
                        proof.write_bytes(run.stdout)
                    if sample:
                        writer.writerow([slots, tensor.stat().st_size, len(claim), sample, name,
                                         elapsed // 1000, round(cost * 1_000_000), int(rss.read_text())])


if __name__ == "__main__":
    main()
