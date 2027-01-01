"""Finite values of the logistic triangle sums by exact summation by parts."""

from math import comb, factorial
from fractions import Fraction as Q
from collections import defaultdict
from functools import cache
from arc import HALF, divlambda, add, one, mul, dx, form, full


# Small rational vectors in the basis 1,log2,zeta(2),zeta(3),H_cutoff.
def plus(*rows):
    z = defaultdict(int)
    for row in rows:
        for i, v in row.items():
            z[i] += v
    return {i: v for i, v in z.items() if v}


def scale(row, c):
    return {i: v * c for i, v in row.items() if v * c}


@cache
def pole(a, i):
    if a <= 0 or i not in (1, 2, 3):
        raise ValueError((a, i))
    if a == 1:
        return {4: Q(1)} if i == 1 else {i: Q(1)}
    if a == HALF:
        return {4: Q(1), 1: Q(2)} if i == 1 else {i: Q(2**i - 1)}
    return plus(pole(a - 1, i), {0: -1 / (a - 1) ** i})


@cache
def trip(d, h):
    if d == h:
        return pole(d, 3)
    return plus(
        scale(pole(d, 2), 1 / (h - d)),
        scale(pole(h, 1), 1 / (h - d) ** 2),
        scale(pole(d, 1), -1 / (h - d) ** 2),
    )


@cache
def aux(a, h):
    """sum_{n>=0} trigamma(n+a)/(n+h)."""
    if a > 1:
        return plus(aux(a - 1, h), scale(trip(a - 1, h), -1))
    if h > 1:
        return plus(aux(a, h - 1), scale(pole(a, 2), -1 / (h - 1)), trip(a, h))
    if a != 1 or h not in (1, HALF):
        raise ValueError(("trigamma argument", a, h))
    return {3: Q(2) if h == 1 else Q(7, 2)}


@cache
def bern(n):
    if not n:
        return Q(1)
    return -sum(comb(n + 1, i) * bern(i) for i in range(n)) / (n + 1)


@cache
def bp(n, x):
    return sum(comb(n, i) * bern(i) * x ** (n - i) for i in range(n + 1))


@cache
def const_sum(L, s, i):
    if s is None:
        return {0: (bern(i + 1) - bp(i + 1, L)) / (i + 1)}
    return pole(L - s, i)


@cache
def trigsum(L, s, i):
    unit = Q(1) if L.denominator == 1 else HALF
    if s is not None:
        if i != 1:
            raise ValueError("multiple trigamma pole")
        return aux(L + unit, L - s)
    # ΔF(lambda)=lambda^i, F=B_(i+1)/(i+1).
    # F(N) psi'(N+unit) - F(L) psi'(L+unit)
    # + sum F(lambda+1)/(lambda+unit)^2.
    f0 = sum(
        (-1) ** (t - 1) * bp(t - 1, unit) * comb(i + 1, t) * bern(i + 1 - t)
        for t in range(1, i + 2)
    ) / (i + 1)
    z = [{0: f0}, scale(pole(L + unit, 2), -bp(i + 1, L) / (i + 1))]
    for t in range(i + 2):
        v = comb(i + 1, t) * bp(i + 1 - t, 1 - unit) / (i + 1)
        if not v:
            continue
        if t < 2:
            z.append(scale(pole(L + unit, 2 - t), v))
        else:
            z.append({0: v * (bp(t - 1, unit) - bp(t - 1, L + unit)) / (t - 1)})
    return plus(*z)


def accumulate(out, r, vec, w):
    if not w:
        return
    for channel, v in vec.items():
        out[r, channel] += w * v


@cache
def single(a, b, odd, L):
    """Single exact J at a possibly resonant lambda, through rho^0."""
    if L < 0:
        value = scale(single(a, b, odd, -L), -1)
        out = defaultdict(int, value)
        for (r, _, _), v in full(a, b, odd, L).items():
            out[r, 0] += v
            if r == -2:
                out[0, 2] -= 2 * v
    else:
        z, y = form(a, b, odd, L)
        out = defaultdict(int)
        for (r, _, _), v in z.items():
            accumulate(out, r, pole(L + (Q(1) if L.denominator == 1 else HALF), 2), v)
        for (r, _, _), v in y.items():
            out[r, 0] += v
            if r == -2:
                out[0, 2] -= 4 * v
    return {i: v for i, v in out.items() if v}


@cache
def weighted(a, b, odd, L0, p):
    """Sum J(lambda)/(lambda-p), or sum J if p=None, lambda=L0+l."""
    step = Q(1) if a.denominator == 1 else HALF
    L = max(L0, step + 2)
    if p is not None and L <= p:
        raise ValueError(("misplaced pole", p, L0))
    out = defaultdict(int)
    for j in range(int(L - L0)):
        v = 1 if p is None else 1 / (L0 + j - p)
        for i, w in single(a, b, odd, L0 + j).items():
            out[i] += v * w
    z, y = form(a, b, odd)
    if p is not None:
        z, y = divlambda(z, p), divlambda(y, p)
    for (r, s, i), w in z.items():
        accumulate(out, r, trigsum(L, s, i), w)
    for (r, s, i), w in y.items():
        accumulate(out, r, const_sum(L, s, i), w)
    return {i: v for i, v in out.items() if v}


@cache
def spectrum(k, a, c, L):
    # f(l)/(2 lambda), l=lambda-L
    row = mul(one, Q(factorial(a) * factorial(c), 2 * factorial(k + 1)))
    for i in range(1, k - c + 1):
        row = add(dx(row, None), mul(row, i - L))
    for i in range(k - a + 1, k + 2):
        row = divlambda(row, L - i)
    row = divlambda(row, Q(0))
    if any((s is None and i > 0) or (s is not None and i != 1) for (r, s, i) in row):
        raise ArithmeticError(("spectral pole", k, a, c, L, row))
    return {s: v for (r, s, i), v in row.items()}


@cache
def edge(k, a, c, L, x, y, odd):
    return plus(
        *(scale(weighted(x, y, odd, L, p), v) for p, v in spectrum(k, a, c, L).items())
    )
