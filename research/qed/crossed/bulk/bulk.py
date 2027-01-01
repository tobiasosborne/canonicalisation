"""Finite projective integral in a symmetric analytic regulator."""

import sys
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from arc import HALF
from sums import plus, scale, edge, weighted, form

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from banana import modes, signbin, binomial, conv

sys.path.pop(0)


def nz(row):
    return {i: v for i, v in row.items() if v}


def validate(trace):
    """The two independent reflections and the vanishing boundary mode."""
    exceptional = defaultdict(int)
    for (k, a, c, o, l, m, v), weight in trace.items():
        if not (0 <= a <= k <= 2 and 0 <= c <= k and abs(v) <= 2):
            raise ArithmeticError("unsupported rank or frequency")
        if any((u - v) % 2 for u in (o, l, m)):
            raise ArithmeticError("frequency parity")
        for r, t in ((-1, 1), (1, -1)):
            if weight != trace.get((k, a, c, o, r * l, t * m, r * t * v)):
                raise ArithmeticError("broken reflection")
        if (k, a, c) == (2, 0, 0):
            exceptional[o - v, l - m] += weight
    if nz(exceptional):
        raise ArithmeticError("uncancelled collinear endpoint")


@cache
def modes4():
    validate(modes())
    z = defaultdict(int)
    for (k, a, c, o, l, m, v), weight in modes().items():
        p = abs(v)
        for odd in range(1 + bool(p)):
            for d, w in enumerate(signbin(v)):
                for e, x in enumerate(signbin(l)):
                    for f, y in enumerate(signbin(m)):
                        if (e - f) % 2:
                            continue
                        X = (2 * (c - k) + 1 + odd, (d + e) // 2, (p + abs(l)) // 2)
                        Y = (2 * (a - k) + 1 + odd, (d + f) // 2, (p + abs(m)) // 2)
                        for i, t in enumerate(signbin(o)):
                            key = (
                                k,
                                min(a, c),
                                max(a, c),
                                p,
                                odd,
                                (d + e) % 2,
                                *sorted([X, Y]),
                                2 + k + (p - abs(o)) // 2,
                                a + c - 3 * k - 1 + d + e + f + i + odd,
                            )
                            sgn = 1 if not odd else (-1 if v > 0 else 1)
                            z[key] += (
                                sgn
                                * weight
                                * w
                                * x
                                * y
                                * t
                                * Q(2) ** (k - 1 - a - c)
                                * 4
                                * Q(4) ** (a + c - 2 * k + odd)
                            )
    for k, _, _, _, radial, parity, _, _, _, s in nz(z):
        if radial != parity or (s + k + 1) % 2 or s + k + 1 < -4:
            raise ArithmeticError("unsupported trace shape")
    return nz(z)


@cache
def coeffs(p, odd, n):
    if odd:
        if p == 1:
            return [{0: Q(1)}] * (n + 1)
        return [{0: Q(j + 2), 1: Q(j)} for j in range(n + 1)]
    ch = [
        {(0, 0): 1},
        {(0, 0): 1, (2, 0): 1, (1, 1): 2},
        {(0, 0): 1, (4, 0): 1, (2, 0): 6, (1, 1): 8, (3, 1): 8, (2, 2): 8},
    ][p]
    ps = binomial(Q(-1, 2), n)
    z = [defaultdict(int) for _ in range(n + 1)]
    for (i, d), w in ch.items():
        for l in range(n - i + 1):
            for r in range(n - i - l + 1):
                z[i + l + r][d + r - l] += ps[l] * ps[r] * w
    t = conv([1, 1], [(-1) ** j * x for j, x in enumerate(binomial(-2 * p, n))], n)
    u = [plus(*(scale(z[i], t[j - i]) for i in range(j + 1))) for j in range(n + 1)]
    return [u[0]] + [
        plus(
            *(scale(u[i], Q(i * comb(2 * j, j - i), j * 4**j)) for i in range(1, j + 1))
        )
        for j in range(1, n + 1)
    ]


def polymul(p, q):
    z = defaultdict(int)
    for i, x in p.items():
        for j, y in q.items():
            z[i + j] += x * y
    return nz(z)


@cache
def regulator(n):
    # log of (1-(atanh(TX)/atanh(T))²)/(1-X²)
    c = [
        sum(Q(1, (2 * i + 1) * (2 * j - 2 * i + 1)) for i in range(j + 1))
        for j in range(n + 1)
    ]

    def logarithm(p):
        z = [{}]
        for j in range(1, n + 1):
            z.append(
                plus(
                    p[j],
                    *(scale(polymul(z[i], p[j - i]), -Q(i, j)) for i in range(1, j)),
                )
            )
        return z

    a = logarithm([dict.fromkeys(range(j + 1), v) for j, v in enumerate(c)])
    b = logarithm([{0: v} for v in c])
    log = [plus(x, scale(y, -1)) for x, y in zip(a, b)]
    halfsquare = [
        plus(*(scale(polymul(log[i], log[j - i]), HALF) for i in range(j + 1)))
        for j in range(n + 1)
    ]
    return [[{0: 1}] + [{} for i in range(n)], log, halfsquare]


@cache
def arcrows(shape, j, n):
    a, d, r = shape
    a = Q(a, 2) + j
    inv = [(-1) ** i * x for i, x in enumerate(binomial(-a - r, n))]
    out = [defaultdict(int) for _ in range(n + 1)]
    for shift, row in enumerate(regulator(n)):
        for t, px in enumerate(row):
            for power, v in px.items():
                for h, y in enumerate(inv[: n - t + 1]):
                    m = d + power + h
                    for l in range(m + 1):
                        out[t + h][a + l, shift] += v * y * comb(m, l) * (-4) ** l
    return [nz(r) for r in out]


@cache
def radial(k, a, c, p, e, odd, j, x, y):
    # s^(l+j) from endpoint, shifted by one half for even radial moments
    return plus(
        *(
            scale(edge(k, a, c, d + Q(1 + e, 2), x, y, odd), v)
            for d, v in coeffs(p, e, j)[j].items()
        )
    )


@cache
def block(k, a, c, p, e, odd, X, Y, n):
    out = [defaultdict(int) for _ in range(n + 1)]
    for j in range(n + 1):
        for i, row in enumerate(arcrows(X, j, n - j)):
            for h, col in enumerate(arcrows(Y, j, n - j)[: n - j - i + 1]):
                for (x, r), u in row.items():
                    for (y, l), v in col.items():
                        if r + l > 2:
                            continue
                        val = radial(k, a, c, p, e, odd, j, *sorted([x, y]))
                        for (z, ch), w in val.items():
                            if z + r + l <= 0:
                                out[j + i + h][z + r + l, ch] += u * v * w * 16**j
    return [nz(r) for r in out]


def series(n):
    z = [defaultdict(lambda: defaultdict(int)) for k in range(3)]
    for (k, a, c, p, e, odd, X, Y, h, s), wt in modes4().items():
        m = n - (s + k + 1) // 2
        if m < 0:
            continue
        row = block(k, a, c, p, e, odd, X, Y, m)
        for j, hc in enumerate(binomial(h, m)):
            if not hc:
                continue
            for i, pol in enumerate(row[: m - j + 1]):
                for key, v in pol.items():
                    z[k][s + 2 * (i + j)][key] += wt * hc * (-1) ** j * v
    return [{i: nz(row) for i, row in rows.items() if nz(row)} for rows in z]


def evaluate(n):
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer n >= 2")
    z = series(n)
    t = [HALF]
    for i in range(1, n + 3):
        t.append(-sum(t[j] * t[i - 1 - j] for j in range(i)) / (2 * (2 * i + 1)))
    inv = [2]
    for i in range(1, n + 3):
        inv.append(-2 * sum(t[j] * inv[i - j] for j in range(1, i + 1)))
    powers = {0: [1] + [0] * (n + 2)}
    for j in range(1, 2 * n):
        powers[j] = conv(powers[j - 1], t, n + 2)
    for j in range(1, 8):
        powers[-j] = conv(powers[1 - j], inv, n + 2)
    for i in range(2, n + 1):
        rows = []
        for k, r in enumerate(z):
            v = []
            for j, c in r.items():
                assert (j + k + 1) % 2 == 0
                d = i - (j + k + 1) // 2
                if d >= 0:
                    v.append(scale(c, powers[j][d] * factorial(2 * i - k - 1)))
            rows.append(plus(*v))
        yield i, plus(*rows)


if __name__ == "__main__":
    print(len(modes4()))
    for i, v in evaluate(int(sys.argv[1])):
        print(i, v)
    for f in [block, radial, edge, weighted, form]:
        print(f.__name__, f.cache_info())
