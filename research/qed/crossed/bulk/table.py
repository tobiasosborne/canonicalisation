"""Reproduce the exact regulated crossed bulk rows."""

from pathlib import Path
from argparse import ArgumentParser

from checks import verify
from fast import run

PATH = Path(__file__).with_name("coefficients.csv")
KEYS = [(-2, 0), (-1, 0), (0, 0), (0, 2), (0, 3)]


def table(n=50, verbose=False):
    lines = ["n,double,simple,rational,zeta2,zeta3"]
    for i, row in run(n, verbose).items():
        verify(i, row)
        lines.append(",".join([str(i), *(str(row.get(k, 0)) for k in KEYS)]))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    result = table(verbose=args.verbose)
    if args.check:
        if result != PATH.read_text():
            raise SystemExit("bulk table mismatch")
    else:
        PATH.write_text(result)
    print("verified 49 projective bulk rows")
