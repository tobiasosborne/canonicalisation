"""One raw ABAB pairing, b^(2n), divided by Gamma(1+epsilon)^3.

UV terms only. The complementary convergent integral is defined in README.md.
No three-loop input is used here.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "twoloop"))
from diagonal import batch as lower
sys.path.pop(0)


def product(a, b):
    x, y, z = a
    u, v, w = b
    return x*u, x*v+y*u, x*w+y*v+z*u


def regulator(n, one, two):
    """Poles and finite restoration with exponential damping on A and C."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer n >= 2")
    m = product((4*n-4, 2, 0), one)
    if two[0] != -3*m[0]/4:
        raise ArithmeticError("wrong sunset pole")
    t = product((16, -24, 4), two)
    p = product((6, -7, Q(9, 2)), m)
    return tuple(4**(n+1)*(x+y) for x, y in zip(t, p))


def batch(limit):
    if type(limit) is not int or limit < 2:
        raise ValueError("expected an integer n >= 2")
    data = lower(limit)
    return {n: regulator(n, *data[n][:2]) for n in range(2, limit+1)}


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("limit", type=int, nargs="?", default=4)
    for n, row in batch(cli.parse_args().limit).items():
        print(n, *row)
