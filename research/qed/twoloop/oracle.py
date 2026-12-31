"""Small independent oracle for bare[-1..1] along a specified two-plane ray.

Expand the raw tanh propagators, evaluate Clifford words at integral d and
interpolate the Gaussian integrand. No import from the production calculation.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import factorial


def mul(a, b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(len(a))]


def inv(a):
    x = [1/a[0]]
    for n in range(1, len(a)):
        x.append(-sum(a[i]*x[n-i] for i in range(1, n+1))/a[0])
    return x


def add(a, b):
    return [x+y for x, y in zip(a, b)]


def scale(c, a):
    return [c*x for x in a]


def line(f, s, n):
    """tanh(sqrt(f) s)/[sqrt(f) s] by the ODE tanh' = 1-tanh^2."""
    u = [F(1)]
    for j in range(1, n+1):
        u.append(-f*s*s*mul(u, u)[j-1]/(2*j+1))
    return u


def block(f, s, t, w, n):
    a, b = line(f, s, n), line(f, t, n)
    ab = mul(a, b)
    det = add(scale(1-w, ab), scale(w, add(scale(s, a), scale(t, b))))
    spin = [F(0)] + scale(f*s*t, ab[:-1])
    v = mul([(2*j+1)*z for j, z in enumerate(a)],
            [(2*j+1)*z for j, z in enumerate(b)])
    return inv(det), spin, mul(v, inv(det))


def scalar(word):
    """Normalized Clifford trace, by anticommuting adjacent generators."""
    active = set()
    sign = 1
    for i in word:
        if sum(j > i for j in active) % 2:
            sign = -sign
        active.symmetric_difference_update({i})
    return 0 if active else sign


@cache
def contraction(d):
    # Coefficients of each axis type and pair of spin projectors.
    tab = {}
    for axis in range(-1, d):
        planes = [i for i in range(2) if axis < 0 or axis//2 != i]
        for size in range(len(planes)+1):
            for subset in combinations(planes, size):
                blade = [] if axis < 0 else [axis]
                for i in subset:
                    blade += [2*i, 2*i+1]
                # i^2 per matched spin factor, (-i)^2 per vector pair.
                tr = (-1)**(size+(axis >= 0)) * sum(
                    scalar([mu]+blade+[mu]+blade) for mu in range(d))
                key = min(axis//2, 2), subset
                tab[key] = tab.get(key, 0) + tr
    return tab


def sample(n, x, y, s, w):
    blocks = [block(f, s, 1-s, w, n) for f in (x, y)]
    det = mul(blocks[0][0], blocks[1][0])
    weights = {}
    for family, subset in contraction(8):
        series = det
        for i in subset:
            series = mul(series, blocks[i][1])
        if family in (0, 1):
            series = mul(series, blocks[family][2])
        weights[family, subset] = series[n]*(w/2 if family >= 0 else 1)
    for sector in (False, True):
        # d=4,6,8 means eps=0,-1,-2. Dependence is at most quadratic.
        a, b, c = [sum(v*weights[key] for key, v in contraction(d).items()
                       if (key[0] >= 0) == sector) for d in (4, 6, 8)]
        yield a, (3*a-4*b+c)/2, (a-2*b+c)/2


def basis(nodes, x):
    p = [F(1)]
    for y in nodes:
        if x != y:
            p = scale(1/(x-y), add(scale(-y, p)+[0], [0]+p))
    return p


def harmonic(n, power=1):
    return sum(F(1, i**power) for i in range(1, n+1))


@cache
def weights(t, r, j):
    """Expand the raw gamma products by logarithmic derivatives."""
    a = F(factorial(t-1), j+1)
    b = 2*harmonic(t-1) + harmonic(j+1)
    if r:
        a *= F(factorial(r-1)**2, factorial(2*r-1))
        b += 2*(harmonic(r-1)-harmonic(2*r-1))
        return 0, a, a*b
    c = -4*harmonic(t-1, 2) + harmonic(j+1, 2)
    return 2*a, 2*a*b, a*(b*b+c)


def raw(n, x, y):
    """[t^n] along (xt,yt), for n >= 2. Integrate the Lagrange basis."""
    us = [F(1, i+2) for i in range(n+1)]
    ks = [s*(1-s) for s in us]
    ws = [F(i, n+2) for i in range(n+2)]
    out = [F(0)]*3
    for s, k in zip(us, ks):
        for w in ws:
            for t, p in zip((2*n-1, 2*n-2), sample(n, x, y, s, w)):
                for r, a in enumerate(basis(ks, k)):
                    for j, b in enumerate(basis(ws, w)):
                        out = add(out, scale(-a*b/4, mul(p, weights(t, r, j))))
    return tuple(out)
