"""Three-loop Euclidean vacuum reduction. All coefficients are exact in d."""
from functools import cache
from itertools import combinations
from math import factorial
from rational import d, Rat, ZERO, ONE


class Basis(tuple):
    """Coefficients of T (three tadpoles), M (mixed banana), N (massive banana)."""
    def __add__(self, other):
        return Basis(a+b for a, b in zip(self, other, strict=True))

    def __sub__(self, other):
        return Basis(a-b for a, b in zip(self, other, strict=True))

    def __mul__(self, scalar):
        return Basis(a*scalar for a in self)

    def __truediv__(self, scalar):
        return Basis(a/scalar for a in self)

    def json(self):
        return {k: v.json() for k, v in zip('TMN', self, strict=True)}


Z = Basis((ZERO, ZERO, ZERO))
T = Basis((ONE, ZERO, ZERO))
M = Basis((ZERO, ONE, ZERO))
N = Basis((ZERO, ZERO, ONE))


def images(n):
    """Pull back all powers, including numerators, by the square symmetries."""
    a, b, c, h, u, v = n
    for i, j, k, l in ((a,b,c,h), (b,a,h,c), (c,h,a,b), (h,c,b,a)):
        yield i, j, k, l, u, v
        yield i, k, j, l, v, u


def canonical(n):
    # With one missing corner place it at H. With two place them at A,H.
    # Otherwise move a largest power to B, or a nonzero photon power to U.
    return max(images(n), key=lambda x: (x[3] <= 0, x[0] <= 0, x[1], abs(x[4]), x))


@cache
def rising(x0, slope, n):
    x = x0 + d*slope/2
    if n < 0:
        return ONE / rising(x0+n, slope, -n)
    result = ONE
    for k in range(n):
        result = result * (x+k)
    return result


@cache
def mixed(b, c, u, v, s):
    """Gamma ratio I_{d+2s}(0,b,c,0,u,v) / M_d."""
    w = u+v
    return (rising(-1,1,s-u+1) * rising(-1,1,s-v+1)
            * rising(2,-1,w-2-s) * rising(4,-3,b+c+w-4-3*s)
            * rising(3,-2,b+w-3-2*s) * rising(3,-2,c+w-3-2*s)
            / rising(0,1,s) / rising(6,-4,b+c+2*w-6-4*s)
            / (factorial(b-1)*factorial(c-1)*factorial(u-1)*factorial(v-1)))


# det of a triple of line vectors squared is one except on these four faces.
DEPENDENT = {(0,1,4), (0,2,5), (1,3,5), (2,3,4)}


@cache
def moment(n, s=0):
    """Remove a numerator with one Schwinger derivative at shifted dimension."""
    a, b, c, h, u, v = n
    if a == h == 0:
        return mixed(b, c, u, v, s)
    i = 0 if a < 0 else 3
    seed = list(n)
    seed[i] += 1
    total = ZERO
    for j, k in combinations(range(6), 2):
        if i in (j,k) or not seed[j]*seed[k] or tuple(sorted((i,j,k))) in DEPENDENT:
            continue
        child = seed.copy()
        child[j] += 1
        child[k] += 1
        total += moment(tuple(child), s+1) * (seed[j]*seed[k])
    return moment(tuple(seed), s) + total * (d/2+s)


def integral(a, b, c, h, u, v):
    return solve(*canonical((a,b,c,h,u,v)))


@cache
def solve(a, b, c, h, u, v):
    if min(b, c) <= 0:  # no pair of opposite massive corners
        return Z
    if a <= 0:
        if min(u, v) <= 0:
            return Z
        return M * moment((a,b,c,h,u,v))
    if h <= 0:
        return adjacent(a,b,c,h,u,v)
    return crossed(a,b,c,h,u,v)


def crossed(a,b,c,h,u,v):
    I = integral
    if b > 1:
        b -= 1
        # q·∂q and r·∂q, with seeds U+ and V+ respectively.
        plus = (I(a,b,c,h,u+1,v)*(d-2*u-2-b-h)
                + I(a-1,b+1,c,h,u+1,v)*b + I(a,b,c-1,h+1,u+1,v)*h)
        minus = (I(a,b+1,c,h-1,u,v+1)*b + I(a,b,c,h,u,v+1)*(h-b)
                 - I(a,b-1,c,h+1,u,v+1)*h)
        if u:
            minus += (I(a-1,b,c,h,u+1,v+1) + I(a,b,c,h-1,u+1,v+1)
                      - I(a,b-1,c,h,u+1,v+1) - I(a,b,c-1,h,u+1,v+1))*u
        return (plus + minus)/(2*b)
    # All four corners simple. Use uniform scaling and transitivity.
    if u == v == 0:
        return N
    w = u if u > 0 else u+1
    pinch = I(0,2,1,1,w,v)*2
    lo = (6+2*w+2*v-3*d)/4
    hi = d-2*w-2
    if u > 0:
        return (I(1,1,1,1,u-1,v)*lo - pinch)/hi
    return (I(1,1,1,1,u+1,v)*hi + pinch)/lo


def adjacent(a,b,c,h,u,v):
    I = integral
    if b > 1:
        b -= 1
        value = (I(a,b,c,h,u+1,v)*(d-2*u-2-b-h) + I(a-1,b+1,c,h,u+1,v)*b)
        if h:
            value += (I(a,b,c-1,h+1,u+1,v) - I(a,b,c,h+1,u,v))*h
        return value/b
    if a > 1:
        a -= 1
        # Change x=p holding y=p+q and z=p+r fixed.
        value = I(a,b,c,h,u,v)*(2*a+u+v-d)
        if h:
            # b=c=1, so pinching either of them gives a scaleless subloop.
            value += (I(a,b,c,h+1,u-1,v) + I(a,b,c,h+1,u,v-1)
                      + I(a,b,c,h+1,u,v)*2)*h
        if u:
            value += I(a-1,b,c,h,u+1,v)*u
        if v:
            value += I(a-1,b,c,h,u,v+1)*v
        return value/(2*a)
    if h < 0:
        # Eliminate a dotted B between two shears at different seeds.
        value = I(1,2,1,h+1,u-1,v-1) - I(0,2,1,h,u,v)
        if h+1:
            value -= I(1,1,1,h+2,u-1,v-1)*(h+1)
        if u-1:
            value -= I(0,1,1,h+1,u,v)*(u-1)
        return value/(d-u-2-h)
    if u == v == 0:
        return T
    w = u if u > 0 else u+1
    pinch = I(0,1,1,0,w,v)*(w-1) + I(0,2,1,0,w,v)*2
    lo = 1+w-d
    hi = (d-2*w-1)*2
    if u > 0:
        return (I(1,1,1,0,u-1,v)*lo - pinch)/hi
    return (I(1,1,1,0,u+1,v)*hi + pinch)/lo


def reduce_terms(terms):
    if type(terms) is not list:
        raise ValueError("expected an array of terms")
    combined = {}
    for term in terms:
        if type(term) is not dict or set(term) != {'powers', 'num', 'den'}:
            raise ValueError("expected powers, num and den")
        for p in term.values():
            if type(p) is not list or not p or any(type(x) is not int for x in p):
                raise ValueError("nonempty integer arrays required")
        if len(term['powers']) != 6:
            raise ValueError("need exactly six powers")
        key = canonical(term['powers'])
        combined[key] = combined.get(key, ZERO) + Rat(term['num'], term['den'])
    value = Z
    for key, coefficient in combined.items():
        if coefficient:
            value += solve(*key)*coefficient
    return value
