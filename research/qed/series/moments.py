"""Sparse homogeneous numerator expansion. No symbolic algebra dependencies."""
from collections import defaultdict
from functools import cache
from math import comb, factorial, prod, isqrt

from kernel import PAIRS, spin_routes, minors, add

BITS = 6


def powers(code, count):
    return tuple((code >> (BITS*i)) % (1 << BITS) for i in range(count))


def multiply(p, q):
    out = defaultdict(int)
    for i, x in p.items():
        for j, y in q.items():
            out[i+j] += x*y
    return {i: x for i, x in out.items() if x}


def convolution(p, q, order):
    out = [{} for _ in range(order+1)]
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q[:order-i+1]):
                if y:
                    add(out[i+j], multiply(x, y))
    return out


@cache
def compositions(n, m):
    if m == 1:
        return [(n,)]
    return [(x,) + tail for x in range(n+1) for tail in compositions(n-x, m-1)]


def orbit(code, sector):
    """Permutations preserving U, with photon labels transported."""
    a,b,c,d,e,f = powers(code,6)
    if sector == "A":
        seq = ((a,b,c,d,e,f),(a,d,c,b,e,f),(c,d,a,b,f,e),(c,b,a,d,f,e))
    else:
        seq = ((a,b,c,d,e,f),(d,c,b,a,e,f),(b,a,d,c,e,f),(c,d,a,b,e,f),
               (b,c,d,a,f,e),(c,b,a,d,f,e),(a,d,c,b,f,e),(d,a,b,c,f,e))
    return {i + (j << BITS) + (k << (2*BITS)) + (l << (3*BITS)) +
            (u << (4*BITS)) + (v << (5*BITS)) for i,j,k,l,u,v in seq}


def fold(p, sector):
    """Push a polynomial to representatives, summing all coefficients."""
    out = {}
    seen = set()
    for code in p:
        if code not in seen:
            indices = orbit(code,sector)
            seen.update(indices)
            total = sum(p.get(k,0) for k in indices)
            if total:
                out[min(indices)] = total
    return out


def expand(sector, n, integrated=False):
    """Integer-scaled output (scale, rows[(shift, spectator block count)]).

    Each encoded monomial in a row is divided by scale * U0^(d/2+shift).
    A common factor U0^(-delta/2) is included in this convention.
    """
    if type(n) is not int or n < 0:
        raise ValueError("invalid index")
    r = len(PAIRS[sector])
    m = 2*r
    order = 2*n
    if order+(r+n)*(r+1) >= 1 << BITS:
        raise ValueError("increase BITS before expanding this order")
    # For p prime, valuation_p((j+1)!) <= j by the digit sum formula.
    scale = prod(p for p in range(2,order+2)
                 if all(p % k for k in range(2,isqrt(p)+1)))
    steps = [1 << (i*BITS) for i in range(3*r)]

    @cache
    def series(mark, charge):
        out = [{} for _ in range(order+1)]
        for weight, k, selected in minors(sector, mark):
            if k > order or (k and charge == 0):
                continue
            monomial = sum(steps[i] for i in range(3*r)
                           if i not in selected and (not mark or i not in mark))
            term = [{monomial: weight*(scale*charge)**k}]
            if not (mark and not charge):
                for i in range(m):
                    if mark and i in mark:
                        continue
                    v = int(i not in selected)
                    part = [{j*steps[i]: scale**j//factorial(j+v)} if j % 2 == 0 else {}
                            for j in range(order-k+1)]
                    term = convolution(term, part, order-k)
            for j, row in enumerate(term):
                add(out[j+k], row)
        return out

    U = series(None, 1)
    assert all(not x for x in U[1::2])
    delta = [{}]+U[1:]
    if integrated and r == 2:
        for row in delta:
            for index, value in row.items():
                if any(row.get(i) != value for i in orbit(index,sector)):
                    raise ArithmeticError("denominator lost its symmetry")

    @cache
    def spin_terms(spin):
        out = [{} for _ in range(order+1)]
        for k, row in enumerate(out):
            for ix in compositions(k, m):
                a = prod((scale*w)**p//factorial(p) for w, p in zip(spin, ix))
                if a:
                    row[sum(x*y for x,y in zip(ix, steps))] = a
        return out

    groups = {}
    for (blocks, pairs), freq in spin_routes(sector).items():
        k = len(pairs)
        phys = sum(q != 0 for i, j, q in pairs)
        key = blocks, k, phys
        if key not in groups:
            groups[key] = [{} for _ in range(order+1)]
        spin = [{} for _ in range(order+1)]
        for vector, coeff in freq.items():
            for row, terms in zip(spin, spin_terms(vector)):
                add(row, terms, coeff)
        for i, j, q in pairs:
            spin = convolution(spin, series((i, j), q), order)
        for row, terms in zip(groups[key], spin):
            add(row, terms)

    for key, numerator in groups.items():
        assert all(not row for row in numerator[1::2])
        if integrated and r == 2:
            groups[key] = [fold(p,sector) for p in numerator]
    out = defaultdict(dict)
    factor = [{0:1}]
    for j in range(n+1):
        combined = {}
        for (blocks,k,phys), numerator in groups.items():
            a = 2**(r-k)*(-1)**j*comb(1+phys+j, j)
            if (blocks,k) not in combined:
                combined[blocks,k] = [{} for _ in range(order+1-2*j)]
            for dest, row in zip(combined[blocks,k],numerator):
                add(dest,row,a)
        for (blocks,k), numerator in combined.items():
            row = {}
            for t, f in enumerate(factor):
                if f:
                    add(row, multiply(f,numerator[order-t]))
            if integrated and r == 2:
                row = fold(row,sector)
            add(out[k+j,blocks],row)
        if j != n:
            factor = convolution(factor,delta,order)
    return 2**r*scale**order, dict(out)


def evaluate_moments(data, times, U0, spectators):
    from fractions import Fraction
    factor, out = data
    v = 0
    for (shift, blocks), row in out.items():
        p = sum(a*prod(t**k for t,k in zip(times, powers(code, len(times))))
                for code, a in row.items())
        v += Fraction(p*prod(spectators-i for i in range(blocks)), factor*U0**(2+shift))
    return v


if __name__ == "__main__":
    from kernel import basis, evaluate, jet, cleared
    for sector in ("two", "A", "X"):
        r = len(PAIRS[sector])
        point = tuple(range(1, 3*r+1))
        u = jet(cleared(sector, point), 0)[0]/2**(2*r)
        table = basis(sector, point, 3)
        for n in (2, 3):
            data = expand(sector, n)
            for extra in range(2*r+1):
                assert evaluate_moments(data, point, u, extra) == evaluate(table, extra)[n]
            print(sector, n, sum(map(len, data[1].values())), "moment monomials")
