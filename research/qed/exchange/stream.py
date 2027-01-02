"""Compare freshly generated rows on standard input with the stored ones."""
import csv
from pathlib import Path
import sys

QED = Path(__file__).resolve().parents[1]


def stored():
    """The expected line for each order, in the format of generate.py."""
    with (QED/"matching/streamed.csv").open(newline="") as f:
        rows = {r["n"]: [r["n"], r["Xd"], r["Xs"], r["Xr"]] for r in csv.DictReader(f)}
    with (QED/"crossed/coefficients.csv").open(newline="") as f:
        for r in csv.DictReader(f):
            rows[r["n"]].append(r["X_zeta3"])
    if list(rows) != [str(n) for n in range(2, 51)]:
        raise ArithmeticError("expected every stored order from 2 to 50")
    return {n: " ".join(row) for n, row in rows.items()}


def compare(lines, orders):
    """Every requested order must arrive once, in order, with equal text."""
    want = stored()
    seen = []
    for line in lines:
        n = line.split(" ", 1)[0]
        if len(seen) == len(orders) or n != orders[len(seen)] or line.rstrip("\n") != want[n]:
            raise ArithmeticError(f"generated row {n} differs from the stored one")
        seen.append(n)
        print(f"n={n} agrees", flush=True)
    if seen != orders:
        raise ArithmeticError(f"only {len(seen)} of {len(orders)} rows were generated")
    print(f"{len(seen)} generated rows equal the stored ones.")


if __name__ == "__main__":
    compare(sys.stdin, sys.argv[1:])
