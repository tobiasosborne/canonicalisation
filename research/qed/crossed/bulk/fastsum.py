"""Accelerated sums for positive arc exponents. Arguments A,B,L,P are doubled.

The telescoping relations are section 4 of README.md. Every exact division
is checked, and every channel that leaves the scalar seeds is accounted for.
"""

from functools import cache
from fractions import Fraction as Q
from math import lcm, factorial
from sums import weighted, single, pole, full, spectrum, edge


def ex(n, d):
    v, r = divmod(n, d)
    if r:
        raise ArithmeticError(("nonexact", d))
    return v


def divide(v, d):
    return tuple(ex(t, d) for t in v)


def channels(row, kept, tail=0):
    """Finite channels of a scalar row. Refuse to drop anything else.

    The cutoff channel 4 is never silently lost. It must equal the
    coefficient that the caller restores by other means.
    """
    row = dict(row)
    if row.pop((0, 4), 0) != tail:
        raise ArithmeticError("unexpected harmonic tail")
    out = tuple(row.pop((0, j), 0) for j in kept)
    if row:
        raise ArithmeticError(("dropped channel", row))
    return out


class Moment:
    def __init__(self, n):
        self.scale = 2 ** (8 * n + 42) * lcm(*range(1, 4 * n + 33)) ** 4

    def scaled(self, x):
        return ex(x.numerator * self.scale, x.denominator)

    @cache
    def B(self, s):
        return ex(self.scale * factorial(s - 1) ** 2, factorial(2 * s - 1))

    @cache
    def head(self, A, B, L):
        """Reflection at the negative half indices. L is positive."""
        v = self.asc(A, B, L)[0]
        if L < A:
            d = self.scale
            for M in A, B:
                i = (M + L) // 2
                d = ex(d * factorial(i - 1) * factorial(M - i - 1), factorial(M - 1))
            return d - v[0], -v[1], 0, 0
        row = full(Q(A, 2), Q(B, 2), 0, Q(L, 2))
        if set(row) - {(r, None, 0) for r in (0, -1, -2)}:
            raise ArithmeticError("unexpected bilateral pole")
        d, e, f = (self.scaled(row.get((r, None, 0), 0)) for r in (0, -1, -2))
        return d - v[0], -v[1] - 2 * f, e, f

    @cache
    def asc(self, A, B, L):
        """J, U, V, W for positive arc powers and positive lambda."""
        if A > B:
            return self.asc(B, A, L)
        s = (A + B) // 2
        C = self.B(s)
        if B <= 2:
            args = Q(A, 2), Q(B, 2), 0, Q(L, 2)
            # J_l decays as C/l, so the unweighted sum has harmonic tail C.
            v = channels(single(*args), (0, 2))
            u = channels(
                weighted(*args, None), (0, 2), Q(factorial(s - 1) ** 2, factorial(2 * s - 1))
            )
            J, U = [tuple(map(self.scaled, row)) for row in (v, u)]
        else:
            b = B - 2
            j, u, v, w = self.asc(A, b, L)
            d = 4 * b * (b + 1)
            t = self.B(s - 1)
            J = divide(((b * b - L * L) * j[0] + 2 * L * t, (b * b - L * L) * j[1]), d)
            U = divide((b * b * u[0] - 4 * w[0], b * b * u[1] - 4 * w[1]), d)
        a = (L - A) * (L - B)
        V = divide((2 * (L - 2 * s) * C - a * J[0], -a * J[1]), 8 * s)
        E = ex(-A * B * C, 4 * (2 * s + 1))
        W = divide(
            (
                2 * a * C + 8 * E - L * a * J[0] - 8 * s * V[0] - 2 * A * B * U[0],
                -L * a * J[1] - 8 * s * V[1] - 2 * A * B * U[1],
            ),
            8 * (2 * s + 1),
        )
        return J, U, V, W

    @cache
    def polebase(self, L, P):
        """Rational part of sum 1/(l-p). The cutoff cancels against U, and
        log 2 can occur only for p=0, where the recursion multiplies by p."""
        row = pole(Q(L - P, 2), 1)
        if row.get(4) != 1 or set(row) - {0, 4, 1} or (P and row.get(1)):
            raise ArithmeticError("unexpected pole sum")
        return row.get(0, 0)

    @cache
    def K(self, A, B, L, P):
        if A > B:
            return self.K(B, A, L, P)
        if B <= 2:
            row = weighted(Q(A, 2), Q(B, 2), 0, Q(L, 2), Q(P, 2))
            return tuple(map(self.scaled, channels(row, (0, 2, 3))))
        b = B - 2
        R = self.K(A, b, L, P)
        J, U, V, W = self.asc(A, b, L)
        h = self.polebase(L, P)
        H = ex(h.numerator * self.B((A + b) // 2), h.denominator)
        w = b * b - P * P
        d = 4 * b * (b + 1)
        return divide(
            (
                w * R[0] - 4 * V[0] - 2 * P * (U[0] - H),
                w * R[1] - 4 * V[1] - 2 * P * U[1],
                w * R[2],
            ),
            d,
        )

    def positive(self, A, B, L, P):
        """Odd coordinates occur precisely for integral powers."""
        if P is None:
            J, U, V, W = self.asc(A, B, L)
            if A % 2:
                return U + (0, self.B((A + B) // 2))
            return divide(
                (4 * W[0], 4 * W[1], 0, -ex(A * B * self.B((A + B) // 2), A + B + 1)),
                A * B,
            )
        R = self.K(A, B, L, P)
        if A % 2:
            return R + (0,)
        J, U, V, W = self.asc(A, B, L)
        h = self.polebase(L, P)
        H = ex(h.numerator * self.B((A + B) // 2), h.denominator)
        return divide(
            (
                P * P * R[0] + 4 * V[0] + 2 * P * (U[0] - H),
                P * P * R[1] + 4 * V[1] + 2 * P * U[1],
                P * P * R[2],
                0,
            ),
            A * B,
        )

    @cache
    def edge(self, k, a, c, L, A, B):
        """Weighted radial sums including possible negative powers."""
        if A <= 0:
            row = edge(k, a, c, Q(L, 2), Q(A, 2), Q(B, 2), 1 - A % 2)
            if set(row) - set(variables):
                raise ArithmeticError(row)
            return tuple(self.scaled(row.get(i, 0)) for i in variables)
        R = Z = V = H = U = D = 0
        for p, w in spec(k, a, c, L):
            # L < 0 requires the positive tail plus a finite signed head.
            r, z, v, h = self.positive(A, B, max(L, 1), p)
            R += ex(w.numerator * r, w.denominator)
            Z += ex(w.numerator * z, w.denominator)
            V += ex(w.numerator * v, w.denominator)
            H += ex(w.numerator * h, w.denominator)
        if L < 0:
            for i, h in enumerate(headspec(k, a, c, L)):
                r, z, u, d = self.head(A, B, -L - 2 * i)
                R += ex(h.numerator * r, h.denominator)
                Z += ex(h.numerator * z, h.denominator)
                U += ex(h.numerator * u, h.denominator)
                D += ex(h.numerator * d, h.denominator)
        return R, Z, V, H, U, D, 0, 0


variables = ((0, 0), (0, 2), (0, 3), (0, 4), (-1, 0), (-2, 0), (-1, 2), (-1, 4))


@cache
def spec(k, a, c, L):
    return [
        (None if p is None else int(2 * p), w)
        for p, w in spectrum(k, a, c, Q(L, 2)).items()
    ]


@cache
def headspec(k, a, c, L):
    return [
        sum(w if p is None else 2 * w / (L + 2 * i - p) for p, w in spec(k, a, c, L))
        for i in range((1 - L) // 2)
    ]
