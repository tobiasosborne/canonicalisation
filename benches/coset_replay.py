"""Time separate Rust production and Lean replay processes on descending words (Linux)."""

import argparse
import csv
from math import factorial
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time


def descending(n: int) -> str:
    rows = [f"action-v1 {n} {n} {n-1}", " ".join(map(str, reversed(range(n))))]
    for i in range(n-1):
        p = list(range(n))
        p[i], p[i+1] = p[i+1], p[i]
        rows.append("+ " + " ".join(map(str, p + list(range(n)))))
    return "\n".join(rows) + "\n"


def children_cpu() -> float:
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    return used.ru_utime + used.ru_stime


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--size", type=int, default=20)
    parser.add_argument("--samples", type=int, default=21)
    args = parser.parse_args()
    n = args.size
    if n < 2 or args.samples < 1:
        parser.error("use size >= 2 and a positive sample count")
    expected = (f"verified + {list(range(n))} (group {factorial(n)}, stabiliser 1, "
                f"{factorial(n)} unsigned states)\n").encode()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["n", "proof_bytes", "nodes", "sample", "stage", "wall_us", "cpu_us", "max_rss_kib"])
    with tempfile.TemporaryDirectory(prefix="canon-replay-") as work:
        source = Path(work) / "in.action"
        path = Path(work) / "proof.coset"
        source.write_text(descending(n), encoding="ascii")
        producer = [args.producer, source, str(n*n)]
        proof = subprocess.check_output(producer)
        path.write_bytes(proof)
        nodes = int(proof.split(b"search")[1].split()[0])
        checks = [("before", [args.before, source, path]), ("after", [args.after, source, path])]
        for _, command in checks:
            if subprocess.check_output(command) != expected:
                raise RuntimeError("incorrect warmup answer")
        for sample in range(1, args.samples+1):
            checks.reverse()
            for stage, command in [("produce", producer)] + checks:
                cpu = children_cpu()
                start = time.perf_counter_ns()
                run = subprocess.run(["/usr/bin/time", "-f", "%M", *command],
                                     capture_output=True, check=True)
                elapsed = time.perf_counter_ns() - start
                cost = children_cpu() - cpu
                if run.stdout != (proof if stage == "produce" else expected):
                    raise RuntimeError("certificate or answer changed")
                writer.writerow([n, len(proof), nodes, sample, stage, elapsed // 1000,
                                 round(cost * 1_000_000), int(run.stderr)])
                sys.stdout.flush()


if __name__ == "__main__":
    main()
