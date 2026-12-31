"""Small exact checks for the projective bulk integral."""

from fractions import Fraction as Q
from pathlib import Path
import csv
import sys
import bulk

# Rational and zeta2 finite terms obtained independently by UV conversion
# of the dimensionally regulated low orders. Period from the four-mass cut.
EXPECTED = {
    2: (Q(531193, 540), Q(416, 15)),
    3: (Q(29487467, 5400), -Q(3328, 63)),
    4: (Q(3446554577243, 203212800), Q(3328, 15)),
    5: (Q(137184499120591, 1341204480), -Q(53248, 33)),
    6: (Q(20855236918747333, 1549836288000), Q(5660672, 315)),
}


def verify(n, row):
    path = Path(__file__).resolve().parent.parent / "coefficients.csv"
    with path.open() as f:
        periods = {
            int(record["n"]): Q(record["X_zeta3"]) for record in csv.DictReader(f)
        }
    if n in periods and row.get((0, 3)) != periods[n]:
        raise ArithmeticError(("wrong period", n))
    if n in EXPECTED and (row.get((0, 0)), row.get((0, 2))) != EXPECTED[n]:
        raise ArithmeticError(("wrong finite part", n))
    if set(row) - {(0, 0), (0, 2), (0, 3), (-1, 0), (-2, 0)}:
        raise ArithmeticError(("unexpected residual", n, row))


if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    for i, v in bulk.evaluate(n):
        verify(i, v)
        print(i, v, flush=True)
    for mutation in [{(0, 0): 1}, {(0, 3): 0}, {(0, 4): 1}, {(0, 1): 1}]:
        try:
            verify(2, dict(bulk.evaluate(2))[2] | mutation)
        except ArithmeticError:
            continue
        raise AssertionError("accepted mutation")
