"""Reproduce the exact regulated crossed bulk rows."""

from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

from checks import verify
from fast import run

PATH = Path(__file__).with_name("coefficients.csv")
HEADER = "n,double,simple,rational,zeta2,zeta3"
KEYS = [(-2, 0), (-1, 0), (0, 0), (0, 2), (0, 3)]
LIMIT = 50


def text(rows):
    lines = [HEADER]
    for i, row in rows.items():
        verify(i, row)
        lines.append(",".join([str(i), *(str(row.get(k, 0)) for k in KEYS)]))
    return "\n".join(lines) + "\n"


def read(source=None):
    """Parse the canonical table, orders 2 through 50 without gaps."""
    source = PATH.read_text() if source is None else source
    header, *lines = source.splitlines()
    rows = {}
    for i, line in enumerate(lines, 2):
        n, *fields = line.split(",")
        if n != str(i) or len(fields) != len(KEYS):
            raise ArithmeticError(("malformed row", i))
        rows[i] = dict(zip(KEYS, map(Q, fields)))
    if header != HEADER or list(rows) != list(range(2, LIMIT + 1)):
        raise ArithmeticError("incomplete table")
    if text(rows) != source:
        raise ArithmeticError("noncanonical table")
    return rows


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    result = text(run(LIMIT, args.verbose))
    if args.check:
        if result != PATH.read_text():
            raise SystemExit("bulk table mismatch")
    else:
        PATH.write_text(result)
    print(f"verified {LIMIT - 1} projective bulk rows")
