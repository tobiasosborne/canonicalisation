"""Logistic arc moments as polynomial/trigamma and partial-fraction rows."""

from collections import defaultdict
from functools import cache
from fractions import Fraction as Q
from math import comb, factorial

# A row represents powers of rho, multiplied by polynomials in lambda or
# negative powers of lambda-s. s=None indicates the polynomial part.
HALF = Q(1, 2)
CAP = 4
one = {(0, None, 0): Q(1)}
zero = {}


def add(*rows):
    z = defaultdict(int)
    for row in rows:
        for i, v in row.items():
            z[i] += v
    return {i: v for i, v in z.items() if v}


def mul(row, c, shift=0):
    return {
        (r + shift, s, i): v * c
        for (r, s, i), v in row.items()
        if v * c and r + shift <= CAP
    }


def dx(row, L):
    if L is not None:
        return mul(row, L)
    z = defaultdict(int)
    for (r, s, i), v in row.items():
        if s is None:
            z[r, None, i + 1] += v
        else:
            z[r, s, i] += s * v
            z[r, s if i > 1 else None, i - 1] += v
    return {i: v for i, v in z.items() if v}


def divlambda(row, s):
    z = defaultdict(int)
    for (r, t, i), v in row.items():
        # lambda^i / (lambda-s)
        if t is None:
            for j in range(i):
                z[r, None, i - j - 1] += s**j * v
            z[r, s, 1] += s**i * v
        elif t == s:
            z[r, t, i + 1] += v
        else:
            # 1/((lambda-t)^i (lambda-s))
            for j in range(i):
                z[r, t, i - j] -= v / (s - t) ** (j + 1)
            z[r, s, 1] += v / (s - t) ** i
    return {i: v for i, v in z.items() if v}


def linear(row, d, h=1, inverse=False):
    """Multiply or divide by d+h*rho."""
    if not inverse:
        return add(mul(row, d), mul(row, h, 1))
    if not d:
        return mul(row, Q(1, h), -1)
    z = defaultdict(int)
    for (r, s, i), v in row.items():
        v = v / d
        for j in range(r, CAP + 1):
            z[j, s, i] += v
            v = -h * v / d
    return {i: v for i, v in z.items() if v}


def shift_div(row, s, h, L):
    """Divide by lambda-s-h*rho."""
    if L is not None:
        return linear(row, L - s, -h, True)
    result = zero
    while row:
        step = divlambda(row, s)
        result = add(result, step)
        row = mul(step, h, 1)
    return result


@cache
def boundary(m):
    """B(m+2rho,m+2rho) after removal of Gamma(1+2rho)^2/Gamma(1+4rho)."""
    if m == 1:
        return linear(one, 1, 4, True)
    if m > 1:
        return linear(linear(boundary(m - 1), m - 1, 2), 4 * m - 2, 8, True)
    return linear(linear(boundary(m + 1), 4 * m + 2, 8), m, 2, True)


def raise_arc(i, a, b, L, source):
    top = add(linear(linear(i, a), a), mul(dx(dx(i, L), L), -1))
    if source:
        top = add(top, dx(boundary(a + b), L))
    return linear(linear(top, 2 * a, 2, True), 2 * a + 1, 2, True)


def lower_arc(i, a, b, L, source):
    top = linear(linear(i, 2 * a, 2), 2 * a + 1, 2)
    if source:
        top = add(top, mul(dx(boundary(a + b), L), -1))
    return mul(shift_div(shift_div(top, a, 1, L), -a, -1, L), -1)


@cache
def base(a, b, L, source):
    if a > b:
        return base(b, a, L, source)
    unit = HALF if a.denominator == 2 else Q(1)
    # First increase positive powers, only then cross the exceptional indices.
    if a < unit:
        return lower_arc(base(a + 1, b, L, source), a, b, L, source)
    if b > unit:
        return raise_arc(base(a, b - 1, L, source), b - 1, a, L, source)
    return zero if source else one


@cache
def form(a, b, odd, L=None):
    """Polynomial times trigamma, and rational times gamma ratio."""
    if L is None and a < 0 and b > -a:
        # p^a is a finite sum of exponentials. Its convolution with
        # p^b converges on the whole line since b > -a.
        z = {}
        for i in range(int(-2 * a) + 1):
            d = -a - i
            z[0, -d, 1] = (
                comb(int(-2 * a), i)
                * Q(
                    factorial(int(b + d - 1)) * factorial(int(b - d - 1)),
                    factorial(int(2 * b - 1)),
                )
                * (d * d / (a * b) if odd else 1)
            )
        return {}, z

    def calc(source):
        row = base(a, b, L, source)
        if odd:
            row = dx(dx(row, L), L)
            if source:
                row = add(row, mul(dx(boundary(a + b), L), -1))
            row = linear(linear(row, a, 1, True), b, 1, True)
        return row

    coef = calc(False)
    if any(r < 0 for r, s, i in coef):
        raise ArithmeticError(("resonance", a, b, odd, L, coef))
    coef = {(r, s, i): v for (r, s, i), v in coef.items() if r == 0}
    rat = {key: v for key, v in calc(True).items() if key[0] <= 0}
    if a.denominator == 1:
        rat = add(rat, mul(coef, HALF), mul(dx(coef, L), -1))
        coef = dx(dx(coef, L), L)
    if any(r < -2 for r, s, i in rat):
        raise ArithmeticError("unexpected boundary pole")
    if any(s is not None for r, s, i in coef):
        # Polynomial terms at each pole should have cancelled exactly.
        raise ArithmeticError(("non-polynomial", a, b, odd, L, coef))
    return coef, rat


def gamma_ratio(m, h, inverse=False):
    """Gamma(m+h rho)/Gamma(1+h rho), reciprocal if requested."""
    row = one
    for j in range(min(m, 1), max(m, 1)):
        row = linear(row, j, h, (m < 1) ^ inverse)
    return row


def join(a, b):
    return add(*(mul(b, v, r) for (r, _, _), v in a.items()))


def full(a, b, odd, L):
    r = one
    for x in (a, b):
        for arg, h, inv in [(x + L, 1, False), (x - L, 1, False), (2 * x, 2, True)]:
            if arg.denominator != 1:
                raise ArithmeticError("noninteger gamma")
            r = join(r, gamma_ratio(int(arg), h, inv))
        if odd:
            r = linear(mul(r, L), x, 1, True)
    return {key: v for key, v in r.items() if key[0] <= 0}
