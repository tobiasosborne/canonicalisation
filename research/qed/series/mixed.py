"""Reduce the product of two bubbles via Feynman moments in mixed dimensions.

Imported lazily in reduce.py. A second route, independent of the t+4
denominators of reduce_bubbles. Arguments H,L,M denote h,lambda,mu
with the common -epsilon removed.
"""
from functools import cache
from math import factorial

from rational import ZERO
from reduce import Table, gamma, tad, shifted_master, accumulate


@cache
def sym(a,b):
    """Integer coefficients of x^(a-1)(1-x)^(b-1) plus its reflection."""
    if a < b:
        return sym(b,a)
    if a == b:
        return ((b-1,2),)
    if a == b+1:
        return ((b-1,1),)
    row = dict(sym(a-1,b))
    for k, x in sym(a-2,b):
        row[k+1] = row.get(k+1,0)-x
    return tuple(row.items())


@cache
def single(H,L,e):
    return (gamma(H-e,-1)*gamma(H,-1,-1)*gamma(2-L-H+e,2)
            *gamma(1-H+e,1)*gamma(1-H+e,1)*gamma(2-2*H+2*e,2,-1))


def reduce_mixed(H, bubbles, result):
    mixed = Table()
    for (((a,b),(c,d)),e,f), y in bubbles.rows():
        assert not f
        L, M = H+2-a-b, H+2-c-d
        y = y.over(4*factorial(a-1)*factorial(b-1)*factorial(c-1)*factorial(d-1))
        for r, x in sym(a,b):
            for s, z in sym(c,d):
                key = tuple(sorted(((r,L),(s,M))))+(e,)
                mixed.push(r+s, key, y.times(x*z))

    radial = Table()
    for ((s,M),(r,L),e), y in mixed.rows():
        if not r:
            radial.push(e, (M,L,e), y)
        else:
            for new, w in ((L+1,y.times(1-L,1)),(L,y.times(-1))):
                key = tuple(sorted(((s,M),(r-1,new))))+(e+1,)
                mixed.push(r+s-1,key,w)

    shifts = Table()
    single_weights = {}
    for (L,M,e), y in radial.rows():
        if not e:
            shifts.push(2*H-L-M, (L,M), y)
        else:
            w = y.over(4*(H-e-1),-4)
            radial.push(e-1,(L,M,e-1),w.times(3+e-H-L-M,3))
            accumulate(single_weights,(M,e),w.times(-2)*tad(L,2))
            accumulate(single_weights,(L,e),w.times(-2)*tad(M,2))
    for (L,M), y in shifts.rows():
        if L == H:
            x, z = shifted_master(H)
            result["1"] += y*x
            result["B"] += y*z
        else:
            w = y.over(2*(L+M-2),-4)
            a = w.times(H+L+M-3,-3)
            shifts.push(2*H-L-M-1,tuple(sorted((L+1,M))),a.times(1-2*L,2))
            accumulate(single_weights,(M,0),a*tad(L,1)+w*tad(L,2))
            accumulate(single_weights,(L,0),w*tad(M,2))
    for (L,e), y in single_weights.items():
        result["1"] += y*single(H,L,e)
    single.cache_clear()
