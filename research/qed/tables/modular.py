"""Run the series mixed-dimension route over a prime field in a fresh process.

The arithmetic remembers the first *unknown* power. A cancellation never
turns an unknown tail into an exact zero. No persistent tables are changed.
"""
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "series"))
import reduce
import mixed
sys.path.pop(0)

P = 1_000_000_007


@cache
def inverse(n):
    return pow(n, -1, P)


class Jet:
    def __init__(self, lo, cs):
        self.lo, self.cs = lo, cs

    def times(self, a, b=0):
        if not self or not (a or b):
            return ZERO
        a, b = a % P, b % P
        if not a:
            return Jet(self.lo+1, [b*c % P for c in self.cs])
        if not b:
            return Jet(self.lo, [a*c % P for c in self.cs])
        return Jet(self.lo, [(a*x+b*y) % P for x, y in zip(self.cs, [0]+self.cs)])

    def over(self, a, b=0):
        if not self:
            return ZERO
        if not a:
            return Jet(self.lo-1, self.cs).times(inverse(b))
        inv = inverse(a % P)
        cs, v = [], 0
        for c in self.cs:
            v = (c-b*v)*inv % P
            cs.append(v)
        return Jet(self.lo, cs)

    def __bool__(self):
        return self.cs is not None

    def __add__(self, other):
        if not self:
            return other
        if not other:
            return self
        if self.lo > other.lo:
            return other+self
        d = other.lo-self.lo
        if d >= len(self.cs):
            return self
        cs = self.cs[:d]+[(a+b) % P for a, b in zip(self.cs[d:], other.cs)]
        i = 0
        while i < len(cs) and not cs[i]:
            i += 1
        return Jet(self.lo+i, cs[i:])

    def __mul__(self, other):
        if not self or not other:
            return ZERO
        cs = [sum(a*b for a, b in zip(self.cs, other.cs[i::-1])) % P
              for i in range(min(len(self.cs), len(other.cs)))]
        return Jet(self.lo+other.lo, cs)

    def row(self):
        if not self:
            return (0,)*4
        if self.lo < -3 or self.lo+len(self.cs) <= 0:
            raise ArithmeticError("pole or insufficient modular precision")
        return tuple(self.cs[i-self.lo] if i >= self.lo else 0 for i in range(-3, 1))


ZERO = Jet(0, None)
ONE = Jet(0, [1]+[0]*10)


@cache
def modular(H, a, b, c, d, e, f):
    adj, bub = reduce.Table(), reduce.Table()
    result = defaultdict(lambda: ZERO)
    w = ONE.times(prod(factorial(i) for i in (a, b, c, d)))
    key = reduce.canonical_x(a+1, b+1, c+1, d+1, e, f)
    reduce.x_to_ab(H, [(key, w)], adj, bub)
    reduce.finish_a(H, adj, result)
    mixed.reduce_mixed(H, bub, result)
    rational = (result["1"]+result["G"]).row()
    q, v = result["G"].row(), result["B"].row()
    if any(v[:3]):
        raise ArithmeticError("singular banana coefficient")
    return {"r": rational, "z": (0, 0, 0, (8*q[0]+7*v[3]) % P)}


def main():
    # The unmodified algorithms take their coefficient ring from these
    # constants. This program runs separately from the exact comparisons.
    reduce.ONE, reduce.ZERO = ONE, ZERO
    mixed.ZERO = ZERO
    n = int(sys.argv[1])
    pending = {(tag, (H, 0, n-c, c, 0, H-1, 1))
               for H in range(2, 5) for c in (0, n//3) for tag in "rz"}
    for line in sys.stdin:
        data = line.split()
        tag, idx = data[0], tuple(map(int, data[1:8]))
        if sum(idx[2:5]) <= 6:
            continue
        found = tuple(Fraction(x) for x in data[8:])
        got = tuple(x.numerator*inverse(x.denominator % P) % P for x in found)
        if (tag, idx) not in pending or got != modular(*idx)[tag]:
            raise ArithmeticError(idx)
        pending.remove((tag, idx))
    if pending:
        raise ValueError("missing modular samples")
    print(f"Mixed-dimension replay agreed in both projections on six degree-{n} rows modulo {P}.")


if __name__ == "__main__":
    main()
