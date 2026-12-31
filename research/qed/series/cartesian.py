"""Independent low-order Cartesian check. No imports from the producer.

Rotate coordinates 1,3 by i (zero-based), taking the corresponding
gamma matrices to i gamma. All entries are rational. Work modulo b**5.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod


class Series:
    def __init__(self, a):
        self.v = tuple(map(Q, a))

    def __add__(self, other):
        if not isinstance(other, Series):
            other = const(other)
        return Series(x+y for x, y in zip(self.v, other.v))

    __radd__ = __add__

    def __neg__(self):
        return Series(-x for x in self.v)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Series):
            return Series(x*other for x in self.v)
        return Series(sum(self.v[k]*other.v[n-k] for k in range(n+1))
                      for n in range(5))

    __rmul__ = __mul__

    def inverse(self):
        out = []
        for n in range(5):
            out.append((int(n == 0)-sum(x*self.v[n-j] for j, x in enumerate(out)))
                       / self.v[0])
        return Series(out)


def const(x):
    return Series((x, 0, 0, 0, 0))


B = Series((0, 1, 0, 0, 0))


def inverse(a):
    n = len(a)
    rows = [r[:] + [const(i == j) for j in range(n)] for i, r in enumerate(a)]
    det = const(1)
    for i in range(n):
        diag = rows[i][i]
        det *= diag
        reciprocal = diag.inverse()
        rows[i] = [x*reciprocal for x in rows[i]]
        for j in range(n):
            if i != j:
                x = rows[j][i]
                rows[j] = [u-x*v for u, v in zip(rows[j], rows[i])]
    return det, [r[n:] for r in rows]


def gaussian(s, photons, physical):
    """Dense matrices in one physical 2-plane or a spectator direction."""
    h = [Series((Q(1,t), 0, Q(t,3), 0, -Q(t**3,45))) if physical
         else const(Q(1,t)) for t in s]
    m = len(s)
    k = 2 if physical else 1
    n = (m-1)*k
    M = [[const(0) for _ in range(n)] for _ in range(n)]
    links = [(i, (i+1) % m, x) for i, x in enumerate(h)]
    for i, j, x in links + [(i, j, const(Q(1,t))) for i, j, t in photons]:
        for a, b in ((i, j), (j, i)):
            if not a:
                continue
            for mu in range(k):
                row = (a-1)*k+mu
                M[row][row] += (-1)**mu * x
                if b:
                    M[row][(b-1)*k+mu] -= (-1)**mu * x
    if physical:
        for i in range(m-2):
            for mu in (0, 1):
                a, b = 2*i+mu, 2*i+3-mu
                M[a][b] += (-1)**mu * B
                M[b][a] += (-1)**mu * B
    det, inv = inverse(M)
    weights = {}
    for i, j, x in links:
        for mu in range(k):
            weights[i, mu] = [((a-1)*k+nu, sign*(x if mu == nu else -B))
                              for a, sign in ((i, 1), (j, -1)) if a
                              for nu in range(k)]
    cov = {}
    for i, j in combinations(range(m), 2):
        for mu in range(k):
            for nu in range(k):
                cov[i, j, mu, nu] = sum(
                    x*inv[a][b]*y for a, x in weights[i, mu]
                    for b, y in weights[j, nu])*Q(1,2)
    if physical:
        det = det * (-1)**(m-1)
        return prod(x*x-B*B for x in h)*det.inverse(), cov
    return det, cov


def blade(mask, mu):
    sign = ((mask >> (mu+1)).bit_count() +
            (mu in (1, 3) and (mask >> mu) & 1))
    return (-1)**sign, mask ^ (1 << mu)


def signatures(s, chord, dimensions, pairing):
    """Multiply ordered Cartesian gamma blades. Move spin to the left."""
    out = Counter()
    choices = [(mu, mu, None) for mu in range(dimensions)]
    wick = [(mu, nu, (mu % 2, nu % 2) if mu < 4 else (2, 2))
            for mu in range(dimensions) for nu in range(dimensions)
            if mu == nu or (mu < 4 and mu//2 == nu//2)]
    for terms in product(*([choices]*len(chord)+[wick]*len(pairing))):
        word = [None]*(2*len(s))
        weight = 1
        for (i, j), (mu, nu, key) in zip(chord+pairing, terms):
            if key is None and mu in (1, 3):
                weight *= -1
            offset = int(key is not None)
            word[2*i+offset] = mu
            word[2*j+offset] = nu
        mask = a = b = 0
        for p, mu in enumerate(word):
            if mu is not None:
                sign, mask = blade(mask, mu)
                weight *= sign
            if p % 2:
                a += (-1)**((mask & 3).bit_count())*s[p//2]
                b += (-1)**((mask & 12).bit_count())*s[p//2]
        if mask not in (0, 3, 12, 15):
            raise ArithmeticError("unexpected Clifford residue")
        keys = tuple(key for mu, nu, key in terms if key is not None)
        out[keys, a, b, mask] += 4*weight
    return out


@cache
def hyperbolic(t, odd):
    if odd:
        return Series((0, t, 0, Q(t**3, 6), 0))
    return Series((1, 0, Q(t*t, 2), 0, Q(t**4, 24)))


def oracle(sector, times, dimensions):
    chord = {"A": ((0,1),(2,3)), "X": ((0,2),(1,3)), "two": ((0,1),)}[sector]
    m = 2*len(chord)
    s = times[:m]
    photons = [(i,j,t) for (i,j), t in zip(chord,times[m:])]
    normal, terms = gaussian(s, photons, True)
    _, extra = gaussian(s, photons, False)
    normal *= Q(1, prod(times[m:])**2)
    pairings = [()] + [(p,) for p in combinations(range(m), 2)]
    if m == 4:
        pairings += [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
    total = const(0)
    for pairs in pairings:
        table = signatures(s, chord, dimensions, pairs)
        factors = {}
        for (keys, a, b, mask), weight in table.items():
            if not weight:
                continue
            if keys not in factors:
                factors[keys] = prod(
                    extra[i,j,0,0] if mu == 2 else terms[i,j,mu,nu]
                    for (i,j), (mu,nu) in zip(pairs, keys))
            total += (hyperbolic(a, bool(mask & 3))*hyperbolic(b, bool(mask & 12))
                      * weight * factors[keys])
    return (total*normal).v
