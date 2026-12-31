"""One spinor circle and one photon, from the worldline Green functions.

batch(N)[n] returns U[0..2], V[-1..1] at z^n. Use planes=1 for x^n
in a magnetic field. Stripped factors and derivation are in README.md.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm
from typing import NamedTuple


class Row(NamedTuple):
    """Polynomial in k with one positive denominator. Lowest power first."""
    num: tuple[int, ...]
    den: int = 1

    def strip(self, low, high):
        if any(self.num[:low]) or any(self.num[high+1:]):
            raise ArithmeticError(f"expected k powers {low}..{high}, got {self}")
        return Row(self.num[low:], self.den)


ONE = Row((1,))
K = Row((0, 1))


def products(terms):
    """Sum a list of (integer, polynomial, polynomial) products exactly."""
    d = lcm(*(a.den*b.den for _, a, b in terms))
    out = [0]*max((len(a.num)+len(b.num)-1 for _, a, b in terms), default=0)
    for m, a, b in terms:
        factor = m*(d//(a.den*b.den))
        for i, x in enumerate(a.num):
            if x:
                v = factor*x
                for j, y in enumerate(b.num):
                    out[i+j] += v*y
    while out and not out[-1]:
        out.pop()
    g = gcd(d, *out)
    return Row(tuple(v//g for v in out), d//g)


def times(a, b):
    """Truncated product in field degree, keeping all powers of k."""
    return [products([(1, a[i], b[n-i]) for i in range(n+1)])
            for n in range(min(len(a), len(b)))]


def greens(limit):
    """H = y coth y, c = (cosh y - cosh(ty))/(2 y sinh y), t² = 1-4k."""
    s = [Row((1,), factorial(2*i+1)) for i in range(limit+1)]
    h, c = [], []
    for n in range(limit+1):
        def divide(rhs, prev):
            return products([(1, rhs, ONE)] +
                            [(-1, s[n-i], prev[i]) for i in range(n)])

        h.append(divide(Row((1,), factorial(2*n)), h))
        b = (0,) + tuple(-comb(n+1, i)*(-4)**i for i in range(1, n+2))
        c.append(divide(Row(b, 2*factorial(2*n+2)), c))
    return h, c


def traces(limit, planes):
    """Determinant, k-c, and three trace polynomials A, B and D."""
    h, c = greens(limit)
    diff = times(h, h)
    det = h if planes == 1 else diff.copy()
    diff[1] = products([(1, diff[1], ONE), (-1, ONE, ONE)])  # H² - y²
    hc = times(h, c)
    # A = 4r (H²-y²) c H^(m-2) [(1-r)H + (r-2)y²c], r=2m.
    if planes == 1:
        inner = [products([(-8, p, ONE)]) for p in c]
    else:
        cc = times(c, c)
        inner = [products([(-48, p, ONE)] + ([(32, cc[n-1], ONE)] if n else []))
                 for n, p in enumerate(hc)]
    a = times(diff, inner)
    # B = r H^m [(1-4k) dc/dk - 1 + 2y²c/H], D = 4k H^m.
    r = 2*planes
    derivative = [Row(tuple(i*v for i, v in enumerate(p.num) if i), p.den) for p in c]
    factor = times(det, derivative)
    b, d = [], []
    for n, p in enumerate(det):
        terms = [(r, Row((1, -4)), factor[n]), (-r, p, ONE)]
        if n:
            terms.append((2*r, (c if planes == 1 else hc)[n-1], ONE))
        b.append(products(terms))
        d.append(products([(4, K, p)]))
    delta = [products([(1, K, ONE), (-1, c[0], ONE)])]
    delta.extend(Row(tuple(-x for x in p.num), p.den) for p in c[1:])
    return det, delta, (a, b, d)


def layers(delta, traces):
    """Stream [y^(2n)] (k-c)^j (A,B,D) with k^(1+2j) removed.

    Layer j is indexed by n-j. After the initial support checks every
    multiplication adds at least one field pair and two powers of k.
    """
    if any(delta[0].num):
        raise ArithmeticError("nonzero zero-field displacement")
    step = [p.strip(2, n+1) for n, p in enumerate(delta[1:], 1)]
    rows = tuple([p.strip(1, n+1) for n, p in enumerate(block)] for block in traces)
    for j in range(len(delta)):
        yield j, rows
        rows = tuple(times(block[:-1], step) for block in rows)


def mul(a, b):
    return tuple(sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(a)))


def divide(a, c, slope):
    """Taylor quotient by c + slope*epsilon."""
    q = []
    for x in a:
        q.append((x - (q[-1]*slope if q else 0))/Q(c))
    return tuple(q)


def beta(limit, width):
    """epsilon times the normalized endpoint beta integral, orders 0..width-1."""
    values = [(Q(2),)+(Q(0),)*(width-1)]
    for i in range(limit):
        v = values[i]
        num = tuple(i*x + (v[j-1] if j else 0) for j, x in enumerate(v))
        values.append(divide(num, 4*i+2, 4))
    return values


def average(row, j, moments):
    """The r-th stored coefficient has beta index j+r (never negative)."""
    return tuple(sum(x*moments[j+i][l] for i, x in enumerate(row.num) if x)
                 / Q(row.den) for l in range(len(moments[0])))


def integrate(limit, planes, depth):
    """Return determinant coefficients and the angular integral times epsilon."""
    det, delta, blocks = traces(limit, planes)
    width = depth+2
    moments = beta(limit, width)
    out = [[Q(0)]*width for _ in det]
    h = (4-2*planes, -2)+(0,)*(width-2)
    for j, rows in layers(delta, blocks):
        active = comb(planes+j, j)
        spectator = comb(planes+j-1, j)
        for n, triple in enumerate(zip(*rows, strict=True), j):
            if n < 2:
                continue
            a, b, d = (average(p, j, moments) for p in triple)
            hd = mul(h, d)
            mixed = mul(h, [(active+spectator)*x + spectator*(y-z)
                            for x, y, z in zip(b, d, hd)])
            part = divide([active*x + y for x, y in zip(a, mixed)], j+2, -1)
            for i, x in enumerate(part):
                out[n][i] += x
    return det, out


def radial(n, slope, series):
    for i in range(1, 2*n-2):
        series = tuple(i*x + (slope*series[j-1] if j else 0)
                       for j, x in enumerate(series))
    return series


def batch(limit, planes=2, depth=1):
    """All n=2..limit. Inclusive depths are depth+1 for U and depth for V."""
    if type(limit) is not int or limit < 2 or type(depth) is not int or depth < 0:
        raise ValueError("need integer limit >= 2 and depth >= 0")
    if type(planes) is not int or planes not in (1, 2):
        raise ValueError("one or two equal active planes required")
    det, angular = integrate(limit, planes, depth)
    out = {}
    for n in range(2, limit+1):
        scale = 4**n if planes == 2 else 1
        u = Q(det[n].num[0], det[n].den*scale)
        one = radial(n, 1, (u,)+(Q(0),)*(depth+1))
        two = tuple(-x/(16*scale) for x in radial(n, 2, angular[n]))
        if two[0] + 3*(n-1)*one[0]:
            raise ArithmeticError(f"uncancelled pole at n={n}")
        out[n] = one, two
    return out


def quartic(depth=1):
    """Return the coefficients of x²+y² and xy, each as (U, V)."""
    pure = batch(2, 1, depth)[2]
    equal = batch(2, 2, depth)[2]
    mixed = tuple(tuple(16*b - 2*a for a, b in zip(x, y, strict=True))
                  for x, y in zip(pure, equal, strict=True))
    return pure, mixed


def finite(n, pair):
    """Two-loop finite part on shell after checking the common pole."""
    u, v = pair
    if v[0] + 3*(n-1)*u[0]:
        raise ArithmeticError("uncancelled pole")
    return v[1] + (4*(n-1)+Q(3, 2))*u[0] + 3*(n-1)*u[1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=2)
    parser.add_argument("--depth", type=int, default=1)
    args = parser.parse_args()
    pairs = [(f"z^{args.n}", batch(args.n, depth=args.depth)[args.n])]
    if args.n == 2:
        pairs = list(zip(("x²+y²", "xy"), quartic(args.depth))) + pairs
    for name, pair in pairs:
        print(name)
        print(f"  U[0..{args.depth+1}]", *pair[0])
        print(f"  V[-1..{args.depth}]", *pair[1])
        print("  on shell", finite(args.n, pair))
