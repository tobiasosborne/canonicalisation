"""Small exact oracle. Evaluate the matrix traces at rational sample points.

Keep both eigenvalues separately, allow unequal fields, sample spectator
multiplicities 0,2,4, interpolate, and integrate with log derivatives.
"""
from fractions import Fraction as Q
from functools import cache
from math import factorial


class Series(tuple):
    """Ordinary Taylor prefix in the signed field (including odd orders)."""

    def __add__(self, other):
        return Series(x+y for x, y in zip(self, other, strict=True))

    def __sub__(self, other):
        return Series(x-y for x, y in zip(self, other, strict=True))

    def __mul__(self, other):
        if not isinstance(other, Series):
            return Series(x*other for x in self)
        return Series(sum(self[j]*other[i-j] for j in range(i+1))
                      for i in range(len(self)))

    def __truediv__(self, other):
        q = []
        for i, x in enumerate(self):
            q.append((x-sum(y*other[i-j] for j, y in enumerate(q)))/other[0])
        return Series(q)


def unit(n):
    return Series([Q(1)] + [Q(0)]*(2*n))


def eigen(n, b, t):
    """H, c, g, g0, f, f0 at signed field b*y with t in [-1,1]."""
    one = unit(n)
    if b == 0:
        return one, one*((1-t*t)/4), one*t, one*0, one, one*0

    def exp(z, i):
        return Q(z**i, factorial(i))

    def even(z, i):
        return exp(z, i) if i % 2 == 0 else Q(0)

    size = len(one)
    cosine = Series(even(b, i) for i in range(size+1))
    sine = Series(Q(b**i, factorial(i+1)) if i % 2 == 0 else Q(0)
                  for i in range(size+1))
    phase = Series(exp(-b*t, i) for i in range(size+1))
    numerator = Series((even(b, i+2)-even(t*b, i+2))/(2*b*b) for i in range(size))
    h = cosine/sine
    c = numerator/sine
    # Retain y^(2n+1) *before* removing the zero constant and dividing by b*y.
    g = Series((phase/sine)[1:]) * Q(-1, b)
    g0 = Series(h[1:]) * Q(-1, b)
    f = Series((phase/cosine)[:size])
    f0 = Series([Q(0), *(sine/cosine)[:size-1]]) * (-b)
    return Series(h[:size]), c, g, g0, f, f0


def last(g, g0, f, f0, factor):
    return (g0-g)*(g-g0+f0*factor) + f*f - f0*f0


def sample(n, fields, t, w, factor):
    """w = photon time / (photon time + T*k), complement of the producer's variable."""
    one = unit(n)
    k = (1-t*t)/4
    determinant = one
    gsum = fsum = gweighted = fweighted = single = one*0
    for field in fields:
        for index, b in enumerate((field, -field)):
            h, c, g, g0, f, f0 = eigen(n, b, t)
            inv = one/(one*w + c*((1-w)/k))
            if index == 0:
                determinant = determinant*h*inv
            gsum, fsum = gsum+g, fsum+f
            gweighted, fweighted = gweighted+g*inv, fweighted+f*inv
            single += last(g, g0, f, f0, factor)*inv

    def value(s):
        boson = (gsum+one*(t*s))*(gweighted+one*(t*s))
        fermion = (fsum+one*s)*(fweighted+one*s)
        total = determinant*(boson-fermion+single+one*((1-t*t)*s))
        if any(total[1::2]):
            raise ArithmeticError("odd term after tracing both eigenvalues")
        return total[-1]/k

    a, b, c = map(value, (0, 2, 4))
    return Series((a, (3*a-4*b+c)/2, (a-2*b+c)/2))


def basis(nodes, x):
    """Coefficients of a cardinal polynomial at node x."""
    p = [Q(1)]
    for y in nodes:
        if x != y:
            p = [(b-a*y)/(x-y) for a, b in zip(p+[0], [0]+p)]
    return p


def harmonic(n, power=1):
    return sum(Q(1, i**power) for i in range(1, n+1))


@cache
def moment(n, i, j):
    """Stripped, shifted radial and beta moments of k^i w^j."""
    p = 2*n-3
    a = Q(-factorial(p)*factorial(j), 16*factorial(j+2))
    b = 2*harmonic(p)+harmonic(j+2)-1
    if i:
        a *= Q(factorial(i-1)**2, factorial(2*i-1))
        b += 2*(harmonic(i-1)-harmonic(2*i-1))
        return Series((0, a, a*b))
    c = -4*harmonic(p, 2)+harmonic(j+2, 2)-1
    return Series((2*a, 2*a*b, a*(b*b+c)))


def raw(n, first, second, factor=2):
    """Coefficient of y^(2n) on the ray (first*y, second*y)."""
    fields = (first, second)
    h, g = (eigen(n, b, Q(0))[0] for b in fields)
    u = (h*g)[-1]*factorial(2*n-3)
    a = harmonic(2*n-3)
    one = (u, u*a, u*(a*a-harmonic(2*n-3, 2))/2)
    ts = [Q(i, n+1) for i in range(n+1)]
    ks = [(1-t*t)/4 for t in ts]
    ws = [Q(i, n) for i in range(n+1)]
    two = Series((0, 0, 0))
    for k, t in zip(ks, ts):
        for w in ws:
            y = sample(n, fields, t, w, factor)
            for i, v in enumerate(basis(ks, k)):
                for j, z in enumerate(basis(ws, w)):
                    two += y*moment(n, i, j)*(v*z)
    return one, tuple(two)
