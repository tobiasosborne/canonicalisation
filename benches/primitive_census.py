"""Time complete census processes, including table construction and output.

Writes one CSV row per process with its user CPU time.
Run with a release build of the primitive_census example. The primitive counts
are checked before any time is reported.
"""

import argparse
import csv
import os
import subprocess
import sys

PRIMITIVE = {12: 1354, 13: 9722, 14: 81305, 15: 755643, 16: 7635677, 17: 82698184}


def measure(command):
    """Output and user seconds of one process."""
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as run:
        text = run.stdout.read().decode()
        _, status, usage = os.wait4(run.pid, 0)
        run.returncode = os.waitstatus_to_exitcode(status)
    if run.returncode:
        raise SystemExit(f"{command} failed")
    return text, usage.ru_utime


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("binary", help="primitive_census example")
    parser.add_argument("--vertices", type=int, nargs="*", default=[13, 14, 15])
    parser.add_argument("--rounds", type=int, default=5)
    args = parser.parse_args()
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["vertices", "detail", "round", "connected", "primitive", "user_s"])
    for round_ in range(args.rounds):
        for n in args.vertices:
            for detail in (False, True):
                command = [args.binary, "count", str(n)] + ["--detail"] * detail
                text, seconds = measure(command)
                fields = dict(w.split("=", 1) for w in text.splitlines()[0].split())
                graphs = sum(int(p.split(":")[1]) for p in fields["orders"].split(","))
                assert graphs == PRIMITIVE[n], (n, graphs)
                row = [n, int(detail), round_, fields["connected"], graphs, f"{seconds:.3f}"]
                out.writerow(row)
                sys.stdout.flush()


if __name__ == "__main__":
    main()
