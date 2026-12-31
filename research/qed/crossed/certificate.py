"""Generate and check every coefficient of the mixed-cut angular sums.

One term is (weight, number of tanh powers below 2k, first k,
             signed exponents of factors 2k+s).
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, factorial, prod

from source import source


def log_moment(b, c, r, a):
    """[A^(a-1) B^(b-1) C^(c-1) H^(-r)] log(R/H), r=1,2.

    For the supported total degree this is polynomial in a of degree < r.
    """
    value = Q(0)
    for q in range(max(b, c)-1, min(r, b+c-2)+1):
        m = comb(r, q)*comb(q, b-1)*comb(b-1, b+c-2-q)
        value -= Q((-1)**(r+b+c)*m, r) * (1 if r == 1 else a+q-2)
    return value


def moments(d, b, c, r):
    """Replace t! times the log coefficient at a=t+1-d by shifted factorials."""
    if r == 0:
        for i in range(d+1):
            yield -1-i, -factorial(d)//factorial(d-i)
    else:
        coeff = log_moment(b, c, r, -d)
        yield 0, coeff
        yield 1, log_moment(b, c, r, 1-d)-coeff


def angular(rows):
    for (x, y, h, z, A, B, H, C, w, f, g, D), weight in rows.items():
        if w % 2:
            raise ValueError("odd spin coefficient")
        for i in range(3):                # extra powers of w²xy
            for j in range(2):            # extra powers of w²hz
                r, c = H-h-j, z+j+1-C
                if r < 0 or not 1 <= c <= r+1:
                    continue
                if r > 2:
                    raise ValueError("unsupported H degree")
                for l in range(3):        # chosen A's from (B-A)^(2m)
                    b = y+i+1-B+l
                    if not 1 <= b <= r+1:
                        continue
                    shift = i+j+w//2       # m=k-shift
                    p = -2*shift           # 2m=2k+p
                    factors = Counter(p+2*u for u in range(1, D+1))
                    factors.update(p-u for u in range(l))
                    factors.update(p+f+u for u in range(i))
                    # (2m+y+i)! / (2m+2D+1)!
                    factors.update(p+u for u in range(1, y+i+1))
                    factors.subtract(p+u for u in range(1, 2*D+2))
                    coeff = Q(weight * (-1)**(l+shift) * factorial(h+j)
                              * factorial(z+j) * comb(g+j-1, j), 2**D*factorial(l)*factorial(i))
                    for delta, mult in moments(A+l, b, c, r):
                        if mult:
                            yield coeff*mult, -(p+x+i+delta), shift+(l+1)//2, factors


# Exact target. Each column gives the coefficients of
# 1, 1/(2k+1), 1/(2k-1), 1/(2k-3), [k=0], [k=1].
TABLE = (
    (-32, 24, 0, 0, 0, 0),
    (32, 80, -32, 0, -168, 0),
    (0, 96, -96, 0, -184, 72),
    (0, 48, -64, 16, Q(-320, 3), 64),
)


def difference(rows, table):
    yield from angular(rows)
    for j, weights in enumerate(table):
        if len(weights) != 6:
            raise ValueError("wrong number of basis columns")
        a, b, c, d, e, f = weights
        yield -a, j, 0, {}
        for v, s in [(b, 1), (c, -1), (d, -3)]:
            yield -v, j, 0, {s: -1}
        for v, k in [(e, 0), (f, 1)]:
            yield -v, j, k, {}
            yield v, j, k+1, {}


def prove(rows, table=TABLE):
    """Check head exactly and clear all denominators on the common tail."""
    terms = list(difference(rows, table))
    start = max(m for _, _, m, _ in terms)
    den = Counter()
    for _, _, m, factors in terms:
        for s, power in factors.items():
            if power < 0:
                if 2*m+s <= 0 and s % 2 == 0:
                    raise ValueError("zero pivot")
                den[s] = max(den[s], -power)
    residual = defaultdict(int)
    for coeff, j, m, factors in terms:
        for k in range(m, start):
            value = coeff*prod(Q(2*k+s)**a for s, a in factors.items() if a)
            residual[j, 'head', k] += value
        # Coefficients in ascending powers of the indeterminate X=2k.
        poly = [coeff]
        for s in den.keys() | factors.keys():
            for _ in range(den[s]+factors.get(s, 0)):
                poly = [s*poly[0]] + [x+s*y for x, y in zip(poly, poly[1:])] + [poly[-1]]
        for k, value in enumerate(poly):
            residual[j, 'poly', k] += value
    for key, v in residual.items():
        if v:
            raise ArithmeticError((key, v))
    return len(terms), start, sorted(den.elements())


if __name__ == "__main__":
    print(len(source()), prove(source()))
