"""Crossed three-loop M(4) and G-channel formulas, raw b^(2n) units."""
from fractions import Fraction as Q
from math import factorial
import sys


def mixed(n):
    """Return coefficient of M at d=4, equivalently three times [ε^-3]Q_G."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer n >= 2")
    h = [Q(1)]
    for k in range(1, n+1):
        h.append(Q(int(k == 1) - sum(h[i]*h[k-i] for i in range(1, k)), 2*k+1))
    return -96*(n+1)*factorial(2*n-1)*h[n] - 24*4**n


if __name__ == "__main__":
    for n in map(int, sys.argv[1:] or [2, 3, 4, 5, 50]):
        m = mixed(n)
        print(n, "M(4)", m, "G lead", m/3, "G zeta3 multiplier", 8*m/3)
