"""Accelerated exact projective calculation in z=sinh²(b/2)."""

from functools import cache
from fractions import Fraction as Q
from math import comb, factorial, lcm
from collections import defaultdict
from bulk import modes4, coeffs, conv
from fastsum import Moment, ex, variables


def regulator(n):
    """Arc correction log Z in z and P=(1-X²)/4."""
    # Direct change T²=z/(1+z) in (atanh(T)²-atanh(TX)²)/(1-X²).
    # At z=0 its coefficient after division by z is 1.
    # Work in powers of X² and transform the logarithm at the end.
    poly = [[Q(1)]]
    for i in range(n + 1):
        if i == 0:
            continue
        row = [Q(0)] * (i + 1)
        for t in range(i + 1):
            c = (
                sum(Q(1, 2 * j + 1) for j in range(t + 1))
                / (t + 1)
                * (-1) ** (i - t)
                * comb(i, t)
            )
            for s in range(t + 1):
                row[s] += c
        poly.append(row)
    # log series via formal derivative
    logs = [[0]]
    for i in range(1, n + 1):
        row = poly[i].copy()
        for j in range(1, i):
            for l, x in enumerate(logs[j]):
                y = Q(j, i) * x
                for m, w in enumerate(poly[i - j]):
                    row[l + m] -= y * w
        logs.append(row)
    # subtract the X=0 value, then transform X²=1-4P
    for i in range(n + 1):
        logs[i][0] = Q(0)
    den = lcm(*(x.denominator for row in logs for x in row))
    log = []
    for i, q in enumerate(logs):
        v = [ex(den * x.numerator, x.denominator) for x in q]
        log.append(
            [
                (-4) ** r * sum(comb(j, r) * v[j] for j in range(r, i + 1))
                for r in range(i + 1)
            ]
        )
    # Only P^0 through P^3 can multiply a double pole.
    half = []
    for i in range(n + 1):
        half.append(
            [
                sum(
                    x * y
                    for j in range(1, i)
                    for a, x in enumerate(log[j][: t + 1])
                    for y in log[i - j][t - a : t - a + 1]
                )
                for t in range(4)
            ]
        )
    return den, log, half


def intbin(h, n):
    if h >= 0:
        return [comb(h, j) for j in range(min(h, n) + 1)]
    return [(-1) ** j * comb(j - h - 1, j) for j in range(n + 1)]


class Fast:
    def __init__(self, n):
        self.n = n
        self.M = Moment(n)
        self.den, self.logs, self.half = regulator(n + 2)
        self.phases = {
            (p, e): coeffs(p, e, n + 2) for p in range(3) for e in range(1 + bool(p))
        }
        self.outer = [defaultdict(lambda: [0] * 13) for k in range(3)]

    @cache
    def vertex(self, shape, j):
        a, d, h = shape
        n = self.n + 2 - j
        t = a + 2 * j + 2 * h
        b = [1]
        for i in range(1, n + 1):
            b.append(ex(-2 * (t + 2 * i - 2) * b[-1], i))
        bits = [comb(d, l) * (-4) ** l for l in range(d + 1)]
        plain = [
            [(i - z, c * b[i - z]) for z, c in enumerate(bits) if 0 <= i - z <= n]
            for i in range(n + d + 1)
        ]

        def scaled(R, maxi):
            out = [[0] * (n + 1) for _ in range(maxi)]
            for i, rec in enumerate(plain[:maxi]):
                for v, c in rec:
                    for m, row in enumerate(R[: n - v + 1]):
                        for z, w in enumerate(row[: maxi - i]):
                            out[i + z][m + v] += c * w
            return [[(y, c) for y, c in enumerate(row) if c] for row in out]

        return plain, scaled(self.logs, n + d + 1), scaled(self.half, 4)

    @cache
    def weights(self, p, e, j):
        return [
            (2 * d + 1 + e, ex(v.numerator * 16**j, v.denominator))
            for d, v in self.phases[p, e][j].items()
        ]

    @cache
    def radial(self, k, a, c, p, e, j, A, B):
        out = [0] * 8
        for L, w in self.weights(p, e, j):
            row = self.M.edge(k, a, c, L, A, B)
            for i, v in enumerate(row):
                if v:
                    out[i] += v * w
        return out

    def accumulate(self, key, w0, j):
        k, a, c, p, e, odd, X, Y, h, s = key
        if e != odd or (s + k + 1) % 2:
            raise ArithmeticError("invalid mode")
        base = (s + k + 1) // 2
        n = self.n - j - base
        if n < 0:
            return
        x, y = X[0] + 2 * j, Y[0] + 2 * j
        power = (X[0] + Y[0]) // 2 + X[2] + Y[2] + j - h - base
        plainX, logX, sqX = self.vertex(X, j)
        plainY, logY, sqY = self.vertex(Y, j)
        # 0 ordered like variables, 1..4 = pole, double, zeta2 pole, cutoff pole;
        # last one = double pole raised twice, 2 common denominator.
        block = [[0] * 13 for _ in range(n + 1)]
        for i, px in enumerate(plainX[: n + X[1] + 1]):
            A = x + 2 * i
            for l, py in enumerate(plainY[: n + Y[1] + X[1] - i + 1]):
                B = y + 2 * l
                val = self.radial(k, a, c, p, e, j, min(A, B), max(A, B))
                for u, v in px:
                    for t, z in py:
                        if u + t <= n:
                            b = block[u + t]
                            f = v * z
                            for q, num in enumerate(val):
                                if num:
                                    b[q] += f * num
                if not any(val[4:]):
                    continue
                if min(i, l) > 1:
                    raise ArithmeticError("nonlocal simple pole")
                for left, right in [(logX[i], py), (px, logY[l])]:
                    for u, v in left:
                        for t, z in right:
                            if u + t <= n:
                                b = block[u + t]
                                f = v * z
                                for q in range(4, 8):
                                    if val[q]:
                                        b[q + 4] += f * val[q]
                if not val[5]:
                    continue
                if max(i, l) > 3:
                    raise ArithmeticError(("nonlocal double pole", i, l, key, j, A, B))
                for left, right, mult in [
                    (sqX[i], py, 1),
                    (px, sqY[l], 1),
                    (logX[i], logY[l], 2),
                ]:
                    for u, v in left:
                        for t, z in right:
                            if u + t <= n:
                                block[u + t][12] += mult * v * z * val[5]
        for i, b in enumerate(block):
            self.collect(k, base + j + i, power, w0, b)

    def collect(self, k, i, power, w0, b):
        for t, w in enumerate(intbin(power, self.n - i)):
            out = self.outer[k][i + t]
            c = w0 * w
            for u in range(13):
                if b[u]:
                    out[u] += c * b[u]

    def compute(self, verbose=False):
        for j in reversed(range(self.n + 3)):
            if verbose:
                print(j, self.M.edge.cache_info(), flush=True)
            for key, wt in modes4().items():
                self.accumulate(key, ex(4096 * wt.numerator, wt.denominator), j)
            self.vertex.cache_clear()
            self.radial.cache_clear()
        for row in self.outer:
            for i, b in row.items():
                for t, Z in enumerate([0, 4, 1, 3]):
                    b[Z] += Q(b[t + 8], self.den)
                b[0] += Q(b[12], 2 * self.den * self.den)
                row[i] = b[:8]
        return self.outer


def finish(rows, n, scale):
    # z=sinh²(b/2), z/b²=(cosh b-1)/(2b²)
    z = [Q(1, 2 * factorial(2 * j + 2)) for j in range(n + 3)]
    inv = [4]
    for i in range(1, n + 3):
        inv.append(-4 * sum(z[j] * inv[i - j] for j in range(1, i + 1)))
    powers = {0: [1] + [0] * (n + 2), -1: inv, -2: conv(inv, inv, n + 2)}
    for j in range(1, n + 1):
        powers[j] = conv(powers[j - 1], z, n + 2)
    s = conv(inv, [Q(1, 2 * factorial(2 * j + 1)) for j in range(n + 3)], n + 2)
    b = [1]
    result = [defaultdict(int) for _ in range(n + 1)]
    for k, row in enumerate(rows):
        b = conv(b, s, n + 2)
        for j, v in row.items():
            term = conv(b, powers[j], n - j)
            for i in range(max(2, j), n + 1):
                w = term[i - j] * Q(factorial(2 * i - k - 1), scale)
                for key, x in zip(variables, v):
                    if x:
                        result[i][key] += x * w
    return {i: {k: v for k, v in result[i].items() if v} for i in range(2, n + 1)}


def run(n, verbose=False):
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer n >= 2")
    f = Fast(n)
    try:
        return finish(f.compute(verbose), n, f.M.scale * 4096)
    finally:
        for method in (
            f.vertex,
            f.radial,
            f.weights,
            f.M.asc,
            f.M.K,
            f.M.B,
            f.M.head,
            f.M.edge,
            f.M.polebase,
        ):
            method.cache_clear()


if __name__ == "__main__":
    import sys
    from checks import verify

    n = int(sys.argv[1])
    for i, row in run(n, True).items():
        print(i, row, flush=True)
        verify(i, row)
