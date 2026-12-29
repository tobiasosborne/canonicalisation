"""Measure component analyses and joins of parts in separate processes.

usage: components.py FLAT_BENCH PARTS_BENCH OUTPUT_FOLDER [GROUP...]

Groups are `flat`, `million`, `dense`, `hard` and `parts`. The default is all.
Raw samples go to components-GROUP.csv, with the peak memory of the process in
the last column. A table of medians is printed. Every process checks that random
renumberings give one canonical form. `dense` and `parts` also check that both
methods find the same order.
"""

from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

# Family, size and number of samples. Each sample is a new random numbering.
FLAT = [("ring", 10_000), ("tree", 10_000), ("cubic", 1_000), ("cubic", 10_000), ("torus", 100),
        ("bubbles", 10_000), ("star", 1_000), ("copies", 500), ("mixture", 1_000)]
MILLION = [("ring", 500_000), ("tree", 500_001), ("torus", 500), ("copies", 16_667),
           ("mixture", 20_834)]
DENSE = [("cubic", 8), ("cubic", 16), ("cubic", 32), ("ring", 8), ("ring", 32), ("ring", 64),
         ("star", 4), ("star", 16), ("star", 32), ("copies", 1), ("copies", 2), ("bubbles", 16)]
HARD = [("cfi", 40), ("cfi", 80), ("cfi", 160), ("latin", 10), ("latin", 20), ("cube", 5)]
PARTS = [("tree", 8, 100), ("tree", 64, 100), ("tree", 64, 1000), ("tree", 256, 1000),
         ("chain", 1000, 1), ("chain", 100_000, 1), ("double", 10, 1), ("double", 60, 1)]
GROUPS = {
    "flat": (0, [(*case, 7) for case in FLAT]),
    "million": (0, [(*case, 3) for case in MILLION]),
    "dense": (0, [(*case, 7, "dense") for case in DENSE]),
    "hard": (0, [(*case, 5) for case in HARD]),
    "parts": (1, [(*case, 3 if case[1] > 1000 else 7) for case in PARTS]),
}


def run(command):
    """Return the CSV rows of a process and its peak resident memory in KiB."""
    # GNU time is small. A child of this process would inherit its peak.
    with tempfile.NamedTemporaryFile("r") as report:
        timed = ["/usr/bin/time", "-f", "%M", "-o", report.name, *command]
        done = subprocess.run(timed, stdout=subprocess.PIPE, text=True, check=True)
        return done.stdout.splitlines(), int(report.read())


def main():
    programs, folder = sys.argv[1:3], Path(sys.argv[3])
    for group in sys.argv[4:] or GROUPS:
        which, cases = GROUPS[group]
        # Two more columns identify the step: the engine, or the step of a join.
        step, time = (4, 6) if which == 0 else (5, 6)
        lines, table = [], []
        for case in cases:
            (header, *rows), memory = run([programs[which], *map(str, case)])
            lines = lines or [header + ",peak_kib"]
            lines += [f"{row},{memory}" for row in rows]
            fields = [row.split(",") for row in rows]
            for name in dict.fromkeys(row[step] for row in fields):
                chosen = [row for row in fields if row[step] == name]
                times = sorted(int(row[time]) for row in chosen)
                ports = max(int(row[3 if which else 2]) for row in chosen)
                label = " ".join(map(str, case[: 3 if which else 2]))
                table.append((label, ports, name, len(times), times[0], median(times), times[-1],
                              memory))
        (folder / f"components-{group}.csv").write_text("\n".join(lines) + "\n")
        print(f"\n{group}: case, ports, step, samples, least / median / largest ms, peak MiB")
        for label, ports, name, count, low, middle, high, memory in table:
            print(f"| {label} | {ports:,} | {name} | {count} | {low / 1000:,.2f} | "
                  f"{middle / 1000:,.2f} | {high / 1000:,.2f} | {memory / 1024:,.1f} |", flush=True)


if __name__ == "__main__":
    main()
