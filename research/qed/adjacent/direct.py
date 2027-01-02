"""Integrate one AABB pairing in position space and compare it with bare.txt.

    python3 -B direct.py 7        about two minutes, any orders from 2 to 11

The integrand and the reduction are those of ../series. Nothing from
adjacent.py, its pair formula or the lower loops enters.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"matching"))
from bridge import CHANNELS, arrays, checked, integrate, project


def stored():
    lines = (HERE/"bare.txt").read_text().splitlines()
    return {int(n): tuple(map(Q, row)) for n, *row in map(str.split, lines)}


def direct(n):
    """Both poles, the rational finite part and the multiplier of zeta(3)."""
    fresh = arrays(integrate("A", n))
    return project(tuple(checked(fresh[name]) for name in CHANNELS))


def compare(n, row, table):
    if row != table[n]:
        raise ArithmeticError(f"position space disagrees with bare.txt at n={n}")


if __name__ == "__main__":
    orders = [int(n) for n in sys.argv[1:]]
    if not orders or not all(2 <= n <= 11 for n in orders):
        sys.exit("usage: direct.py ORDER..., each from 2 to 11")
    table = stored()
    for n in orders:
        compare(n, direct(n), table)
        print(f"AABB n={n} agrees with the position-space integral", flush=True)
