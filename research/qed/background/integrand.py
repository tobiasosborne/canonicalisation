"""Ordered Dirac trace and Schwinger phases, before averaging the field subspace.

Variables are w = i ef/m², four independent k's and D_i = 1 + k_i².
An edge (i,j,h) denotes k_i J^h k_j, h=0,1,2 (so h=2 means -P).
All stored coefficients are exact. No momentum routing until after dressing.
"""

from collections import defaultdict
from fractions import Fraction
from functools import cache, lru_cache
from math import factorial, comb
from itertools import product


def nonzero(table):
    return {k: v for k, v in table.items() if v}


def edge(i, j, h):
    """Normalise J^3 = -J, J^T = -J; return (sign, edge)."""
    sign = 1
    if h:
        sign = (-1)**((h-1)//2)
        h = 2 - h % 2
    if i > j:
        i, j = j, i
        sign *= (-1)**h
    return (0 if i == j and h == 1 else sign), (i, j, h)


def splice(word, b, rank=4):
    """Pair gamma 0 with gamma b. Edges point from each slot to its mate.

    Nonnegative ends are slots and negative ends ~i are external momenta.
    Only the smaller slot of a two-slot edge carries its oriented J power;
    both store its magnitude. Return sign/trace, d-degree, dots, new word.
    """
    a_end, u = word[0]
    b_end, v = word[b]
    s = (-1)**(b-1)
    dots = ()
    degree = 0
    links = list(word)
    if a_end == b:
        if u == 0:
            degree = 1
        else:
            s *= -rank if u == 2 else 0
    else:
        # Chain a_end -> 0 -> b -> b_end
        s *= (-1)**(u + (v if 0 <= b_end < b else 0))
        if a_end < 0 and b_end < 0:
            sign, dot = edge(~a_end, ~b_end, u+v)
            dots = (dot,)
        else:
            # Put slot first, or smaller slot first when two slots remain.
            if a_end < 0 or 0 <= b_end < a_end:
                a_end, b_end = b_end, a_end
                s *= (-1)**(u+v)
            sign, (_, _, power) = edge(0, 1, u+v)
            links[a_end] = (b_end, power)
            if b_end >= 0:
                links[b_end] = (a_end, power)
        s *= sign
    rest = tuple((j-1-(j>b) if j>=0 else j, h)
                 for i, (j, h) in enumerate(links) if i and i != b)
    return s, degree, dots, rest


@lru_cache(maxsize=40000)
def trace(word, rank=4):
    if not word:
        return {(0, ()): 4}
    result = defaultdict(int)
    for b in range(1, len(word)):
        s, dim, dots, rest = splice(word, b, rank)
        if s:
            for (k, more), value in trace(rest, rank).items():
                result[k+dim, tuple(sorted(dots+more))] += s*value
    return nonzero(result)


def push_spin(r, power):
    """Move B^r through one gamma(J^power v) using [B,/v]=2 /Jv."""
    for j in range(r+1):
        sign, (_, _, h) = edge(0, 1, power+j)
        yield comb(r,j)*2**j*sign, h, r-j


@cache
def extend(r, entry, rank=4):
    """Push at most two B's through the next photon and propagator."""
    result = defaultdict(int)
    # Twice the coefficients of (tan power, B power). For one plane
    # sec(ws) exp(ws B) = 1 + tan(ws) B, and B² = -1.
    spin = ((0,0,2), (1,1,2))
    if rank == 4:
        spin += ((2,0,2), (2,2,1))
    for vertex, u, rest in push_spin(r, 0):
        for kind in (-1, 0, 1):
            # -1 is the mass, 0 is /k and 1 is /Jk.
            terms = ((1,-1,rest),) if kind<0 else tuple(push_spin(rest,kind))
            for power, bs, c in spin:
                if power+(kind==1) != entry:
                    continue
                for vector,h,t in terms:
                    # At rank four B³ = -4B. At rank two B² = -1.
                    high = t+bs > rank//2
                    factor = -(rank//2)**2 if high else 1
                    result[u,h,t+bs-2*high] += vertex*vector*c*factor
    return nonzero(result)


def terms(entries, r=0, slots=(), coeff=1, rank=4):
    if not entries:
        yield slots, r, coeff
    else:
        for (u,h,t), c in extend(r, entries[0], rank).items():
            yield from terms(entries[1:],t,slots+((u,h),),coeff*c,rank)


@lru_cache(maxsize=6000)
def spin_trace(labels, entries, rank=4):
    """Coefficient of prod tan(w*s_i)^entries_i in the spin trace.

    At rank four the numerator is [1-i(/k+t/Jk)][1+tB+t²(1+B²/2)].
    B=J_ab gamma_a gamma_b/2. Push all B's right before taking the trace.
    """
    result = defaultdict(int)
    for slots,r,c in terms(entries, rank=rank):
        slashes = sum(h>=0 for _,h in slots)
        if slashes % 2:
            continue
        c *= (-1)**(slashes//2) * 2**(2-r)
        word, seen = [], {}
        for i, (u,h) in enumerate(slots):
            label = labels[i]
            if label in seen:
                j, v = seen[label]
                sign, (_, _, power) = edge(0,1,u+v)
                c *= sign*(-1)**u
                word[j] = (len(word), power)
                word.append((j, power))
            else:
                seen[label] = len(word),u
                word.append(None)
            if h >= 0:
                word.append((~i, h))
        for _ in range(r):
            j = len(word)
            word.extend(((j+1, 1), (j, 1)))
        for key, v in trace(tuple(word), rank).items():
            result[key] += c*v
    return {k: Fraction(v, 2**(len(labels)+2)) for k,v in result.items() if v}


def convolution(a, b, order):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(order+1)]


def radial(order):
    """Laplace transform of tan(ws)^t exp[(tan(ws)/w-s) k J² k]."""
    # tan' = 1 + tan². The extra term supplies tan/ws at the cutoff.
    tan = [0, 1]
    for n in range(1, order+1):
        tan.append(Fraction(sum(tan[j]*tan[n-j] for j in range(n+1)), n+1))
    delta = [0]+tan[2:]
    result = []
    power = [1]+[0]*order
    for _ in range(4):
        rows = []
        series = power
        for ell in range(order//2+1):
            for n, value in enumerate(series):
                if value:
                    # w^n s^(n+ell) (k J² k)^ell
                    c = value * factorial(n+ell) / Fraction(factorial(ell))
                    rows.append((n, n+ell+1, ell, int(c) if c.denominator==1 else c))
            series = convolution(series, delta, order)
        result.append(rows)
        power = convolution(power, tan, order)
    return result


def unphased(labels, order, rank=4):
    """Return coefficient tables keyed by (d degree, denominator powers, dots)."""
    result = [defaultdict(int) for _ in range(order+1)]
    rows = radial(order)
    for ts in product(range(2+rank//2), repeat=len(labels)):
        if sum(ts) > order:
            continue
        spin = spin_trace(labels, ts, rank)
        if not spin:
            continue
        for parts in product(*(rows[t] for t in ts)):
            n = sum(part[0] for part in parts)
            if n > order:
                continue
            powers = tuple(part[1] for part in parts)
            extra, coeff = (), 1
            for i, (_, _, ell, c) in enumerate(parts):
                extra += ((i,i,2),)*ell
                coeff *= c
            for (dim, dots), c in spin.items():
                v = c*coeff
                result[n][dim, powers, tuple(sorted(dots+extra))] += (
                    int(v) if v.denominator==1 else v)
    return [nonzero(r) for r in result]


def gradients(i, powers, dots):
    """Terms of ∂_i: coefficient, powers, residual dots, vector J^h k_j."""
    yield (-2*powers[i], powers[:i]+(powers[i]+1,)+powers[i+1:], dots, i, 0)
    for k, (a,b,h) in enumerate(dots):
        rest = dots[:k]+dots[k+1:]
        if a == i:
            yield (1, powers, rest, b, h)
        if b == i:
            yield ((-1)**h, powers, rest, a, h)


def phase_step(table, pairs, rank=4):
    """Apply sum ∂_i J ∂_j. The Hessian of a single edge also contributes."""
    result = defaultdict(int)
    for (dim, powers, dots), value in table.items():
        for i, j in pairs:
            for c, p, rest, a, u in gradients(i, powers, dots):
                if a == j and u == 1:
                    result[dim, p, rest] += rank*c*value
                for e, q, rem, b, v in gradients(j, p, rest):
                    sign, dot = edge(a, b, u+1+v)
                    if sign:
                        result[dim, q, tuple(sorted(rem+(dot,)))] += (
                            value*c*e*sign*(-1)**u)
    return nonzero(result)


def dressed(labels, order, pairs=((0,1),(2,3)), *, rank=4):
    """Coefficient of (ef/m²)^order, with even order and tr(1)=4."""
    if order < 0 or order % 2 or labels not in ('AA', 'AABB', 'ABAB', 'ABBA'):
        raise ValueError('expected even field order and a supported pairing')
    if len(labels) == 2:
        pairs = ()
    if type(rank) is not int or rank not in (2, 4):
        raise ValueError("the active field has rank two or four")
    tables = unphased(labels, order, rank)
    # Horner form of the phase exponential. Keep its scalar denominator
    # outside the dictionary to do all derivative steps over integers.
    if not pairs:
        return {key:(-1)**(order//2)*v for key,v in tables[-1].items()}
    top, scalar = tables[0], 1
    for j in range(order,0,-1):
        next_top = phase_step(top,pairs,rank)
        scalar *= -2*j
        for key,v in tables[order-j+1].items():
            next_top[key] = next_top.get(key,0) + v*scalar
        top = nonzero(next_top)
    return {key:Fraction((-1)**(order//2)*value,scalar) for key,value in top.items()}
