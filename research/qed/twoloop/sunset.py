"""One closed spinor loop, local 1PI, in two Euclidean field planes.

The coefficient of x^i y^j carries -m^4/(8 pi^2) and R^L (alpha/pi)^(L-1).
one returns Taylor orders 0..depth. bare, insertion and total return Laurent
orders -1..depth. All calculations are exact and use only the standard library.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import cache
from math import factorial, prod


class Poly(dict):
    """Sparse polynomials in k=u(1-u), w and epsilon. Treat as immutable."""

    @classmethod
    def lift(cls, x):
        if isinstance(x, cls):
            return x
        return cls({(0, 0, 0): F(x)}) if x else cls()

    def __add__(self, other):
        out = Poly(self)
        for key, value in Poly.lift(other).items():
            out[key] = out.get(key, 0) + value
            if not out[key]:
                del out[key]
        return out

    __radd__ = __add__

    def __sub__(self, other):
        return self + other * (-1)

    def __rsub__(self, other):
        return other + self * (-1)

    def __mul__(self, other):
        out = Poly()
        rhs = Poly.lift(other)
        for (r, j, l), value in self.items():
            for (s, i, m), v in rhs.items():
                key = r+s, j+i, l+m
                out[key] = out.get(key, 0) + value*v
        return Poly((key, v) for key, v in out.items() if v)

    __rmul__ = __mul__


K, W, E = (Poly({index: F(1)}) for index in [(1, 0, 0), (0, 1, 0), (0, 0, 1)])


@cache
def h(n):
    """[z^(2n)] z coth z by division of cosh z by sinh(z)/z."""
    if n < 0:
        raise ValueError(n)
    return F(1, factorial(2*n)) - sum(h(i)/factorial(2*(n-i)+1) for i in range(n))


@cache
def power_sum(n):
    """u^n + v^n, u+v=1."""
    if n < 2:
        return Poly.lift(2-n)
    return power_sum(n-1) - K*power_sum(n-2)


def pair(n, deriv=False):
    """[z^(2n)] H(uz)H(vz) or D(uz)D(vz)."""
    def c(i):
        return (1-2*i if deriv else 1)*h(i)
    p = Poly()
    kk = Poly.lift(1)
    for i in range(n//2+1):
        p += kk*c(i)*c(n-i)*(power_sum(2*n-4*i) if i*2 != n else 1)
        kk *= K*K
    return p


@cache
def den(n):
    # J = 1+w(v H(uz) + u H(vz) - 1).
    return W*K*power_sum(2*n-1)*h(n) if n else Poly.lift(1)


@cache
def plane(n):
    """P, Q, intermediate numerator/J and U of (6), dividing by J twice for U."""
    p, q, first, second = pair(n), K if n == 1 else Poly(), pair(n, True), Poly()
    for i in range(1, n+1):
        a, b, c, f = plane(n-i)
        p -= den(i)*a
        q -= den(i)*b
        first -= den(i)*c
        second -= den(i)*f
    return p, q, first, second+first


def trace(i, j, d=4-2*E):
    """x^i y^j coefficient after the two Gaussian integrations."""
    a, b, _, c = plane(i)
    f, g, _, t = plane(j)
    pp, pq, qq = a*f, a*g+b*f, b*g
    mass = d*pp + (d-4)*pq + (d-8)*qq
    spectator = (d-2)*pp + (d-6)*pq + (d-10)*qq
    vec = (d-4)*F(1, 2)*spectator + (d-2)*(c*f+t*a) + (d-6)*(c*g+t*b)
    return mass, vec


def rising(count, slope):
    return prod((i+slope*E for i in range(1, count+1)), start=Poly.lift(1))


def divide(num, deno, count):
    """Taylor coefficients of two epsilon polynomials with regular quotient."""
    a = []
    b0 = deno[0, 0, 0]
    for n in range(count):
        a.append((num.get((0, 0, n), 0) - sum(
            a[i] * deno.get((0, 0, n-i), 0) for i in range(n)))/b0)
    return tuple(a)


@cache
def moment(r, j, count):
    """epsilon * U_r W_j after stripping off R^2."""
    num, deno = Poly.lift(2), Poly.lift(1)
    if r:
        v = rising(r-1, 1)
        num, deno = E*v*v, rising(2*r-1, 2)
    return divide(num*factorial(j), deno*rising(j+1, -1), count)


def integrate(poly, depth):
    ans = [F(0)]*(depth+2)
    for (r, j, l), value in poly.items():
        if l <= depth+1:
            for i, t in enumerate(moment(r, j, depth+2-l)):
                ans[i+l] += value*t
    return tuple(ans)


def order(i, j, depth):
    if min(i, j, depth) < 0 or i+j < 2:
        raise ValueError("need i,j,depth >= 0 and i+j >= 2")
    return 2*(i+j)-2


def one(i, j, depth=0):
    p = order(i, j, depth)
    return divide(h(i)*h(j)*rising(p-1, 1), Poly.lift(1), depth+1)


def bare(i, j, depth=0):
    p = order(i, j, depth)
    mass, vec = trace(i, j)
    return integrate(F(-1, 4)*rising(p-1, 2)*((p+2*E)*mass+W*vec), depth)


def insertion(i, j, depth=0):
    p = order(i, j, depth)
    # z1/R = -(3-2E)/(4E(1-2E)), m d/dm = -2(p+E) on the one-loop term.
    return divide(h(i)*h(j)*rising(p, 1)*(3-2*E), 2*(1-2*E), depth+2)


def total(i, j, depth=0):
    result = tuple(b+c for b, c in zip(bare(i, j, depth), insertion(i, j, depth)))
    if result[0]:
        raise ArithmeticError(f"uncancelled pole for {i}, {j}")
    return result


def self_dual(n, depth=1):
    """Return (one[0..depth+1], bare[-1..depth]) at z^n, z=4x=4y."""
    order(n, 0, depth)

    def convert(fn, k):
        series = [fn(n-j, j, k) for j in range(n//2+1)]
        return tuple(sum((2 if 2*j != n else 1)*v for j, v in enumerate(row))/4**n
                     for row in zip(*series))

    return convert(one, depth+1), convert(bare, depth)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int, nargs="?", default=2)
    cli.add_argument("--depth", type=int, default=1)
    args = cli.parse_args()
    order(args.n, 0, args.depth)
    for j in range(args.n//2 + 1):
        i = args.n-j
        print(f"x^{i} y^{j} (symmetric in x,y)")
        for f in (one, bare, insertion, total):
            print(f"  {f.__name__:10}", *f(i, j, args.depth))
    sd1, sd2 = self_dual(args.n, args.depth)
    print(f"z^{args.n}")
    print("  one       ", *sd1)
    print("  bare      ", *sd2)
