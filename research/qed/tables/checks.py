"""Replay small layers with exact regulator dependence, including all exceptions."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

from references import header, reference


def check_rows(lines, expected):
    pending = expected.copy()
    for line in lines:
        fields = line.split()
        idx = fields[0], tuple(map(int, fields[1:8]))
        value = tuple(map(Fraction, fields[8:]))
        if pending.pop(idx, None) != value:
            raise ValueError(f"wrong, duplicate or unsupported row {idx}")
    if pending:
        raise ValueError("incomplete table")


def main():
    if Path(__file__).with_name("seeds.inc").read_text() != "\n".join(header())+"\n":
        raise ValueError("changed exceptional row")
    expected = {}
    for H in range(2, 5):
        for e, f in product(range(1, H), repeat=2):
            for b, c, d in product(range(7), repeat=3):
                if b+c+d <= 6:
                    idx = H, 0, b, c, d, e, f
                    row = reference(*idx)
                    expected["r", idx] = row[:4]
                    expected["z", idx] = (0, 0)+row[4:]
    lines = [line for line in sys.stdin if sum(map(int, line.split()[3:6])) <= 6]
    check_rows(lines, expected)
    row = lines[-1].split()
    row[-1] = str(Fraction(row[-1])+1)
    for mutation in (lines[:-1], lines+lines[:1], lines[:-1]+[" ".join(row)]):
        try:
            check_rows(mutation, expected)
        except ValueError:
            continue
        raise RuntimeError("accepted corrupted stream")
    print(f"Replayed both exceptional reductions and {len(expected)} exact scalar rows.")


if __name__ == "__main__":
    main()
