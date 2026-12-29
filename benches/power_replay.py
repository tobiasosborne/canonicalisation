"""Measure explicit process overhead of compressed power certification on Linux."""

import argparse
import csv
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from coset_replay import children_cpu

BASE = Path(__file__).resolve().parents[1] / "examples/contraction.action"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["copies", "slots", "proof_bytes", "sample", "stage",
                     "wall_us", "cpu_us", "max_rss_kib"])
    with tempfile.TemporaryDirectory() as folder:
        proof_path = Path(folder) / "base.coset"
        rss = Path(folder) / "rss"
        proof = subprocess.run([args.producer, BASE, "1", "+"], check=True,
                               capture_output=True).stdout
        proof_path.write_bytes(proof)
        counts = [1, 250_000, 10**12]
        for sample in range(22):
            counts.reverse()
            for n in counts:
                suffix = (f" {n} copies of [0, 1, 0, 1] "
                          f"(group 8^{n} * {n}!, stabiliser 2^{n} * {n}!)\n")
                rust = (("Negative" if n % 2 else "Positive") + suffix).encode()
                lean = (("verified -" if n % 2 else "verified +") + suffix).encode()
                for name, command, out, err in (
                    ("produce", [args.producer, BASE, str(n), "+"], proof, rust),
                    ("check", [args.checker, BASE, proof_path, str(n), "+"], lean, b""),
                ):
                    cpu = children_cpu()
                    start = time.perf_counter_ns()
                    run = subprocess.run(["/usr/bin/time", "-o", rss, "-f", "%M", *command],
                                         capture_output=True, check=True)
                    elapsed = time.perf_counter_ns() - start
                    cost = children_cpu() - cpu
                    if run.stdout != out or run.stderr != err:
                        raise RuntimeError(f"changed certificate or answer {run!r}")
                    if sample:
                        writer.writerow([n, 4*n, len(proof), sample, name, elapsed // 1000,
                                         round(cost * 1_000_000), int(rss.read_text())])


if __name__ == "__main__":
    main()
