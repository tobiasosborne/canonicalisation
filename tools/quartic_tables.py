"""Reproduce the public quartic count table and check all connected columns."""

import argparse
import csv
from io import StringIO
from math import comb
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "docs" / "data" / "quartic-counts.csv"
KINDS = ("scalar", "tadpole-free", "riemann", "weyl")
TOP = 100


def reconstruct(connected):
    """Expand each factor (1 - x**d)**(-c[d]) by stars and bars."""
    top = len(connected) - 1
    all_counts = [1] + [0] * top
    for degree, count in enumerate(connected):
        if not degree or not count:
            continue
        # A nonempty multiset uses at least one of the new components.
        previous = all_counts.copy()
        for copies in range(1, top // degree + 1):
            # Store the multiplier once, even when count has hundreds of digits.
            ways = comb(count + copies - 1, copies)
            shift = copies * degree
            for n in range(shift, top + 1):
                all_counts[n] += ways * previous[n - shift]
    return all_counts


def calculate(executable, kind, workers):
    output = subprocess.check_output([executable, kind, str(TOP), str(workers)], text=True)
    reader = csv.reader(StringIO(output))
    if next(reader, []) != ["vertices", "all", "connected"]:
        raise ValueError(f"{kind} has an unexpected header")
    rows = [tuple(map(int, row)) for row in reader]
    if len(rows) != TOP + 1 or rows[0] != (0, 1, 0):
        raise ValueError(f"{kind} has a missing degree or invalid constant term")
    for degree, (n, total, connected) in enumerate(rows):
        if n != degree or not 0 <= connected <= total:
            raise ValueError(f"invalid {kind} row at degree {degree}")
    rebuilt = reconstruct([row[2] for row in rows])
    for n, total, _ in rows:
        if rebuilt[n] != total:
            raise ValueError(f"Euler product failed for {kind} at degree {n}")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("--threads", type=int, default=3)
    parser.add_argument("--write", action="store_true", help="replace the published table")
    args = parser.parse_args()
    if args.threads <= 0:
        parser.error("--threads must be positive")
    result = StringIO()
    writer = csv.writer(result, lineterminator="\n")
    writer.writerow(("kind", "degree", "all", "connected"))
    for kind in KINDS:
        rows = calculate(args.producer, kind, args.threads)
        for row in rows:
            writer.writerow((kind, *row))
        print(f"{kind} agrees with the multiset expansion through degree {TOP}", flush=True)

    body = result.getvalue().encode("ascii")
    if args.write:
        TABLE.parent.mkdir(parents=True, exist_ok=True)
        TABLE.write_bytes(body)
    elif TABLE.read_bytes() != body:
        raise SystemExit("generated counts differ from docs/data/quartic-counts.csv")
    else:
        print(f"All {len(KINDS) * (TOP + 1)} rows match the published table.")


if __name__ == "__main__":
    main()
