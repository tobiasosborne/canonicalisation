"""Average powers of a rank-2 or rank-4 partial complex structure over its O(d) orbit.

Polynomials are integer tuples in ascending degree. Delta matchings are
fixed-point-free involutions of the oriented J endpoints.
"""

from collections import defaultdict
from functools import cache, lru_cache
from itertools import permutations
from math import gcd


def trim(p):
    p = tuple(p)
    return p[:next((i+1 for i in reversed(range(len(p))) if p[i]), 0)]


def plus(a, b):
    if len(a) < len(b):
        a,b = b,a
    return trim(tuple(x+y for x,y in zip(a,b))+a[len(b):])


def scale(a, k):
    return tuple(x*k for x in a) if k else ()


def times(a, b):
    if not (a and b):
        return ()
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                out[i+j] += x*y
    return tuple(out)


def divide(a, b):
    """Polynomial long division in Z[d], for exact divisions."""
    q = [0]*(len(a)-len(b)+1)
    while a and len(a) >= len(b):
        k, r = divmod(a[-1], b[-1])
        if r:
            raise ArithmeticError("nonintegral quotient")
        i = len(a)-len(b)
        q[i] = k
        a = plus(a, (0,)*i+scale(b,-k))
    if a:
        raise ArithmeticError("nonzero remainder")
    return trim(q)


def cancel(nums, den, n):
    """Cancel common factors with integral roots in [-2n,2n], and content."""
    def value(p, x):
        y = 0
        for c in reversed(p):
            y = y*x+c
        return y
    for root in range(-2*n, 2*n+1):
        while value(den, root) == 0 and all(value(p,root)==0 for p in nums):
            den = divide(den, (-root,1))
            nums = [divide(p, (-root,1)) for p in nums]
    c = gcd(*den, *(x for p in nums for x in p))
    c *= 1 if den[-1] > 0 else -1
    return [tuple(x//c for x in p) for p in nums], tuple(x//c for x in den)


def matchings(n):
    mate = [-1]*(2*n)
    def visit():
        if -1 not in mate:
            yield tuple(mate)
            return
        i = mate.index(-1)
        for j in range(i+1, 2*n):
            if mate[j] < 0:
                mate[i],mate[j] = j,i
                yield from visit()
                mate[i] = mate[j] = -1
    yield from visit()


def classify(mate):
    """Walk J then delta; record cycle lengths and J orientations."""
    seen, lengths, sign = set(), [], 1
    for i in range(len(mate)):
        if i in seen:
            continue
        j, k = i, 0
        while j not in seen:
            seen.update((j,j^1))
            sign *= -1 if j&1 else 1
            j = mate[j^1]
            k += 1
        if k%2:
            return (), 0
        lengths.append(k)
    return tuple(sorted(lengths)), sign


def loops(a, b):
    seen, count = set(), 0
    for i in range(len(a)):
        if i not in seen:
            count += 1
            j = i
            while j not in seen:
                seen.update((j,a[j]))
                j = b[a[j]]
    return count


def determinant(matrix):
    out = ()
    for perm in permutations(range(len(matrix))):
        inv = sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
        v = ((-1)**inv,)
        for i,j in enumerate(perm):
            v = times(v,matrix[i][j])
        out = plus(out, v)
    return out


@cache
def orbit(n, rank=4):
    """Cramer's rule on the signed cycle types, n = number of J factors."""
    if n < 0 or n%2:
        raise ValueError("expected an even number of J factors")
    groups = defaultdict(list)
    for mate in matchings(n):
        kind, sign = classify(mate)
        if sign:
            groups[kind].append((mate, sign))
    matrix, rhs = [], []
    for kind, members in groups.items():
        ref, direction = members[0]
        rhs.append((direction * rank**len(kind) * (-1)**(n//2),))
        row = []
        for targets in groups.values():
            entry = [0]*(n+1)
            for other, sign in targets:
                entry[loops(ref, other)] += sign
            row.append(trim(entry))
        matrix.append(row)
    den = determinant(matrix)
    if not den:
        raise ArithmeticError("singular matching matrix")
    nums = [determinant([row[:j]+[r]+row[j+1:] for row,r in zip(matrix,rhs)])
            for j in range(len(matrix))]
    nums, den = cancel(nums, den, n)
    return den, tuple((mate, scale(poly,sign))
                      for members,poly in zip(groups.values(),nums)
                      for mate,sign in members)


@cache
def contracted(js, squares, rank=4):
    """Close J² intermediate indices before assigning endpoint vectors."""
    n = js + 2*squares
    _, terms = orbit(n, rank)
    out = defaultdict(tuple)
    for mate, poly in terms:
        links = list(mate)
        # Match the second index of one J to the first of the next.
        dead = set()
        for i in range(2*js+1, 2*n, 4):
            a,b = links[i],links[i+1]
            if a == i+1:
                poly = (0,)+poly
            else:
                links[a],links[b] = b,a
            dead.update((i,i+1))
        live = [i for i in range(2*n) if i not in dead]
        pairs = tuple((k,live.index(links[i])) for k,i in enumerate(live) if i<links[i])
        out[pairs] = plus(out[pairs],poly)
    return {k:v for k,v in out.items() if v}


@cache
def denominator(order, rank=4):
    den = (1,)
    for n in range(2, order+1, 2):
        next_den = orbit(n, rank)[0]
        (factor,), _ = cancel([next_den],den,order)
        den = times(den,factor)
    return den


@lru_cache(maxsize=4000)
def average(dots, order, rank=4):
    """Average nontrivial dots at the common denominator for this order."""
    js = [(a,b) for a,b,h in dots if h==1]
    sq = [(a,b) for a,b,h in dots if h==2]
    n = len(js)+2*len(sq)
    if n%2:
        return {}
    if n > order:
        raise ValueError("too many field factors")
    coeff = divide(denominator(order, rank), orbit(n, rank)[0])
    ends = sum(js+sq, ())
    out = defaultdict(tuple)
    for pairs,poly in contracted(len(js),len(sq),rank).items():
        key = tuple(sorted(tuple(sorted((ends[i], ends[j]))) for i,j in pairs))
        out[key] = plus(out[key],poly)
    return {k:times(v,coeff) for k,v in out.items() if v}
