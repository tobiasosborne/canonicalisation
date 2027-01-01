"""Independent finite-part replay. Uses Cartesian rows and exact Laurent jets.

No imports from the producer. Input and claimed output are separate arguments.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
from pathlib import Path
import sys


class Jet:
    """Known through hi inclusive. Unknown higher terms never read as zero."""
    def __init__(self, lo, hi, coefficients):
        self.hi = hi
        self.c = {i: x for i,x in coefficients.items() if x and i <= hi}
        self.lo = min(self.c, default=hi+1)
        if self.lo < lo:
            raise ArithmeticError("lower bound exceeded")

    def get(self, i):
        if i > self.hi:
            raise ArithmeticError(f"unknown order {i}, only known through {self.hi}")
        return self.c.get(i, 0)

    def __add__(self, other):
        c = self.c.copy()
        for i,b in other.c.items():
            c[i] = c.get(i,0)+b
        return Jet(min(self.lo, other.lo), min(self.hi, other.hi), c)

    def __mul__(self, other):
        hi = min(self.hi+other.lo, other.hi+self.lo)
        c = defaultdict(int)
        for i,x in self.c.items():
            for j,y in other.c.items():
                if i+j <= hi:
                    c[i+j] += x*y
        return Jet(self.lo+other.lo, hi, c)

    def __truediv__(self, other):
        b = other.lo
        first = other.get(b)
        hi = min(self.hi-b, other.hi+self.lo-2*b)
        out = {}
        for i in range(self.lo-b,hi+1):
            t = self.get(i+b)
            for k,x in other.c.items():
                if k > b:
                    t -= x*out.get(i+b-k,0)
            out[i] = Q(t, first)
        return Jet(self.lo-b, hi, out)


# The precision cap is deliberately finite. A run either proves there is
# sufficient headroom for every requested output coefficient or fails.
LIMIT = 10
ZERO = Jet(0,LIMIT,{})
ONE = Jet(0,LIMIT,{0: 1})


def affine(const, slope=0):
    return Jet(0,LIMIT,{0: const, 1: slope})


def polynomial(p):
    x = ZERO
    for a in reversed(p):
        x = x*affine(4,-2) + affine(a)
    return x


# Generate square images as a graph on tuples. Choose a different pivot order
# from the producer, preferring the smallest available dot on a corner.
@cache
def orient(n):
    orbit = {n}
    queue = [n]
    for a,b,c,h,u,v in queue:
        for t in ((a,c,b,h,v,u), (b,a,h,c,u,v)):
            if t not in orbit:
                orbit.add(t)
                queue.append(t)
    def priority(t):
        a,b,c,h,u,v = t
        return h>0, a>0, b<=1, b, u==0, abs(u), t
    return min(orbit, key=priority)


def cartesian(n, i, j):
    """Residual of ∂_i · k_j on integrand. Return integer constants and trace."""
    lines = ((1,0,0), (1,1,0), (1,0,1), (1,1,1), (0,1,0), (0,0,1))
    gram = {(0,0): (2,0,0,0,0,0,-2), (0,1): (-1,1,0,0,-1,0,0),
            (0,2): (-1,0,1,0,0,-1,0), (1,1): (0,0,0,0,2,0,0),
            (1,2): (1,-1,-1,1,0,0,0), (2,2): (0,0,0,0,0,2,0)}
    if i == j:
        yield n, 4,-2
    for l, vec in enumerate(lines):
        if not n[l]*vec[i]:
            continue
        for k,x in enumerate(vec):
            if x:
                for m,g in enumerate(gram[min(k,j), max(k,j)]):
                    if g:
                        key = tuple(a + (t == l) - (t == m) for t,a in enumerate(n))
                        yield key, -n[l]*g,0


def rows(n):
    a,b,c,h,u,v = n
    if b > 1:
        yield 1, (a,b-1,c,h,u+1,v), 1,1
        if h > 0:
            yield -1, (a,b-1,c,h,u,v+1), 1,2
    elif a > 1:
        for i,s in enumerate((1,-1,-1)):
            yield s, (a-1,b,c,h,u,v), i,0
    elif h < 0:
        yield 1, n, 1,1
        yield -1, (a,b,c,h+1,u-1,v), 1,2
    else:
        w = u if u>0 else u+1
        hi = (1,1,1,h,w,v)
        lo = (1,1,1,h,w-1,v)
        if h:
            yield 4, hi, 1,1
            for i in range(3):
                yield 1, lo, i,i
        else:
            yield 2, hi, 1,1
            yield 1, lo, 1,0
            yield 1, lo, 1,1


def gamma_ratio(shifts):
    """Gamma(a+b*e) / Gamma(1+b*e), product with multiplicities."""
    p = ONE
    q = ONE
    for a,b,sign in shifts:
        for j in range(min(1,a),max(1,a)):
            for _ in range(abs(sign)):
                if (a > 1) == (sign > 0):
                    p = p*affine(j,b)
                else:
                    q = q*affine(j,b)
    return p/q


def bubble(u,v,n,m):
    # l-source coefficient of (2 l.k)^n (l²)^m / (n! m!)
    return [(u+v-2-m,1,1), (2-v+m,-1,1), (2-u+m+n,-1,1),
            (u,0,-1), (v,0,-1), (4-u-v+2*m+n,-2,-1)]


def pair(b,c,f):
    # Transferred momentum has index f + epsilon.
    return [(2-f,-2,1), (b+c+f-4,3,1), (b+f-2,2,1), (c+f-2,2,1),
            (2,-1,-1), (b,0,-1), (c,0,-1), (b+c+2*f-4,4,-1)]


@cache
def tensor_ratio(b,c,u,v,n,m,r):
    reference = bubble(1,1,0,0) + pair(1,1,0)
    return gamma_ratio(bubble(u,v,n,m) + pair(b,c,u+v-2-m-r)
                       + [(i,j,-s) for i,j,s in reference])


@cache
def generators(i,j):
    # Coefficient [s^i t^j] of exp(sB+tC+(s+t)U+2l.k X+l²Y),
    # multiplied by i!j!. Variables in each key are B,C,U,K,X,Y,
    # where l=t z-s y, K=(y-z)^2. X,Y count tensor orders n,m.
    if min(i,j)<0:
        return {}
    if i==j==0:
        return {(0,0,0,0,0,0): 1}
    ds = i != 0
    a,b = (i-1,j) if ds else (i,j-1)
    out = defaultdict(int)
    def emit(source, scale, *monomials):
        for key,x in source.items():
            for sign,*powers in monomials:
                entry = list(key)
                for k in powers:
                    entry[k] += 1
                out[tuple(entry)] += x*sign*scale
    # Differentiate the exponential once in s or t.
    f = -1 if ds else 1
    emit(generators(a,b), 1, (1,0 if ds else 1), (1,2), (f,0,4), (-f,1,4), (-1,3,4))
    emit(generators(a-1,b) if ds else generators(a,b-1), a if ds else b,
         (2,0 if ds else 1,5), (-2,5))
    emit(generators(a,b-1) if ds else generators(a-1,b), b if ds else a,
         (-1,0,5), (-1,1,5), (2,5), (1,3,5))
    return {k:x for k,x in out.items() if x}


def moment(n):
    a,b,c,h,u,v = n
    value = ZERO
    for (i,j,k,r,l,m),x in generators(-a,-h).items():
        if b>i and c>j and u>k:
            value = value + affine(x)*tensor_ratio(b-i,c-j,u-k,v,l,m,r)
    return value


@cache
def reduce(n):
    a,b,c,h,u,v = n
    if min(b,c)<=0 or (a<=0 and min(u,v)<=0):
        return ZERO,ZERO,ZERO
    if a<=0:
        return ZERO,moment(n),ZERO
    if a==b==c==1 and h in (0,1) and u==v==0:
        return (ZERO,ZERO,ONE) if h else (ONE,ZERO,ZERO)
    row = defaultdict(lambda: [0,0])
    for s,seed,i,j in rows(n):
        for key,x,y in cartesian(seed,i,j):
            pair = row[orient(key)]
            pair[0] += s*x
            pair[1] += s*y
    x,y = row.pop(n)
    pivot = affine(-x,-y)
    out = [ZERO,ZERO,ZERO]
    for key,(x,y) in row.items():
        if x or y:
            out = [old + affine(x,y)*child for old,child in zip(out, reduce(key))]
    return tuple(val/pivot for val in out)


def add_claim(terms):
    total = [ZERO,ZERO,ZERO]
    for term in terms:
        weight = polynomial(term['num'])/polynomial(term['den'])
        vals = reduce(orient(tuple(term['powers'])))
        total = [x+weight*y for x,y in zip(total, vals)]
    return total


def alternate(total):
    """Grozin, Smirnov, Smirnov (3.1)-(3.3) with Broadhurst B4 through first order."""
    t,m,n = total
    t = t + n*(affine(-4)*affine(2,-2)*affine(2,-2)*affine(1,-6)
               / (affine(1,-2)*affine(4,-6)*affine(2,-6)))
    m = m + n*(affine(0,14)/affine(1,-4))
    remainder = n*(affine(0,16)*affine(0,16)
                   / (affine(2,-2)*affine(1,-2)*affine(4,-6)*affine(2,-6)))
    tadpoles = t*gamma_ratio([(-1,1,3)])
    gamma_args = [(1,-1,1), (-1,1,1), (-1,2,2), (-2,3,1), (-2,4,-1), (1,1,-3)]
    mixed = m*affine(-1)*gamma_ratio(gamma_args)
    if remainder.lo < -1 or mixed.lo < -6:
        raise ArithmeticError("need higher B4 or Gamma coefficients for alternate replay")
    for x in (tadpoles,mixed,remainder):
        x.get(0)
    out = defaultdict(lambda: defaultdict(int))
    for k in range(min(tadpoles.lo, mixed.lo, 0),1):
        out[k]['1'] = tadpoles.get(k) + mixed.get(k)
    for k,monomial,factor in [(1,'Euler',1), (2,'pi^2',Q(1,6)), (3,'zeta3',1),
                              (4,'pi^4',Q(1,90)), (5,'zeta5',1), (6,'pi^6',Q(1,945))]:
        coefficient = Q(sum(sign*(-slope)**k for _,slope,sign in gamma_args),k)*factor
        if k <= 2 and coefficient:
            raise ArithmeticError("unexpected low-order Gamma term")
        for i in range(mixed.lo,1-k):
            out[i+k][monomial] += mixed.get(i)*coefficient
    # Exponentiate the Gamma logarithm. Its first term is at order 3.
    cubic = Q(sum(sign*(-slope)**3 for _,slope,sign in gamma_args),3)
    out[0]['zeta3^2'] += mixed.get(-6)*cubic*cubic/2
    # Broadhurst hep-th/9604128 (18),(40),(43), same normalization as (3.2).
    b4 = [{'a4':16, 'L^4':Q(2,3), 'pi^2*L^2':Q(-2,3), 'pi^4':Q(-13,180)},
          {'zeta5':Q(-239,2), 'a5':96, 'L^5':Q(-4,5), 'pi^2*L^3':Q(4,3), 'pi^4*L':Q(17,15)}]
    for k,entry in enumerate(b4):
        for i in range(remainder.lo,1-k):
            for name,val in entry.items():
                out[i+k][name] += remainder.get(i)*val
    return {str(k): {key: str(v) for key,v in part.items() if v}
            for k,part in out.items() if any(part.values())}


def verify(terms, claim):
    def coeffs(x):
        return type(x) is list and x and all(type(a) is int for a in x)
    if type(terms) is not list:
        raise ValueError("expected an array")
    for term in terms:
        if (type(term) is not dict or set(term) != {'num','den','powers'}
            or not all(coeffs(x) for x in term.values()) or len(term['powers']) != 6):
            raise ValueError("bad input term")
    if set(claim) != {'terms','through','overGammaCubed','masters'} or set(claim['masters']) != set('TMN'):
        raise ValueError("bad claim")
    if type(claim['terms']) is not int or type(claim['through']) is not int:
        raise ValueError("noninteger count or order")
    if claim['terms'] != len(terms) or claim['through'] != 0:
        raise ValueError("term count or order mismatch")
    total = add_claim(terms)
    for key,x in zip('TMN',total):
        item = claim['masters'][key]
        if set(item) != {'num','den'} or not all(coeffs(x) for x in item.values()):
            raise ValueError("bad master")
        y = polynomial(item['num'])/polynomial(item['den'])
        for i in range(min(x.lo,y.lo),4):
            if x.get(i) != y.get(i):
                raise ValueError(f"{key} coefficient mismatch at epsilon^{i}")
        if x.hi < 3 or y.hi < 3:
            raise ArithmeticError("insufficient precision")
    actual = alternate(total)
    if actual != claim['overGammaCubed']:
        raise ValueError(f"Laurent mismatch, computed {actual}")
    return actual


def distinct(pairs):
    if len(dict(pairs)) != len(pairs):
        raise ValueError("duplicate key")
    return dict(pairs)


if __name__ == '__main__':
    data = json.loads(Path(sys.argv[1]).read_text(), object_pairs_hook=distinct)
    claimed = json.loads(Path(sys.argv[2]).read_text(), object_pairs_hook=distinct)
    if type(data) is list:
        print(verify(data, claimed))
    else:
        if not data or not set(data) <= {'AABB','ABAB'} or set(data) != set(claimed):
            raise ValueError("different skeletons")
        for name,terms in data.items():
            print(name, verify(terms, claimed[name]),flush=True)
    print(reduce.cache_info())
