"""Independent exact check using four-dimensional proper-time moments.

The original kernel and unintegrated moments are shared with series/.
No master integrals or dimension-dependent IBP enter this calculation.
See bulk.md for the two finite parts and their order.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial as fac, lcm
import sys

from subtraction import ROOT, lower, regulator
from arcs import projection
from periods import evaluate

sys.path.insert(0, str(ROOT / "series"))
from moments import expand, powers
sys.path.pop(0)


@cache
def harmonic(n):
    return sum((Q(1,i) for i in range(1,n+1)), Q(0))


def nonzero(row):
    return {k:x for k,x in row.items() if x}


def source(n):
    """Expand the four electron powers in the positive-displacement wedge.

    The intermediate stages combine like terms after a,b and again after c.
    They avoid the full Cartesian product of four binomial expansions.
    """
    if type(n) is not int or n<2:
        raise ValueError("expected an integer n >= 2")
    scale, rows = expand("X",n)
    stages = defaultdict(Counter)
    for (q,blocks), tab in rows.items():
        if blocks:
            continue
        for code, val in tab.items():
            a,b,c,t,u,v = powers(code,6)
            w = a+b+c+t+1
            rank = 2*n-(w-1+u+v-3*q)
            if rank not in (0,1,2) or max(u,v)>q:
                raise ArithmeticError("invalid rank or photon degree")
            val *= 4*fac(2*n-rank-1)
            row = stages[q,u,v,w]
            for i in range(a+1):
                m = val*comb(a,i)*(-1)**i
                for j in range(b+1):
                    row[c,t,j,i+b-j] += m*comb(b,j)
    answer = {}
    for (q,u,v,w), first in stages.items():
        U,V = u-q,v-q
        alpha,beta = w+2*U,w+2*V
        second = Counter()
        for (c,t,j,i),m in nonzero(first).items():
            for k in range(c+1):
                second[t,j,k-c,i+k] += m*(-1)**k*comb(c,k)
        out = Counter()
        for (t,j,d,i),m in nonzero(second).items():
            for l in range(t+1):
                A = w+U+V+j+l-t
                r = w+U+d+l-t
                out[A,r,i+l] += m*comb(t,l)
        answer[q,u,v,alpha,beta] = nonzero(out)
    return scale,answer


@cache
def arc(a,b,A):
    """Laurent constant of the Y integral. Keys are powers of R,
    1/(1-R), log R. Keep the two endpoint log R corrections.
    """
    row = Counter()
    for i in range(1,b+1):
        for m in range(b-i+1):
            k = b-i-m
            if k<=A:
                p = (-1)**(A-k+m)*comb(A,k)*comb(a+m-1,m)
                row[m,a+m,0] -= harmonic(i-1)*p
    for i in range(1,a+1):
        for m in range(a-i+1):
            k = a-i-m
            if k<=A:
                p = (-1)**(A-k+b)*comb(A,k)*comb(b+m-1,m)
                row[b-A,b+m,0] -= harmonic(i-1)*p
                row[b-A,b+m,1] -= p
    if A==0:
        row[0,0,1] += Q(1,2)
    if A==a+b:
        row[-a,0,1] -= Q(1,2)
    return nonzero(row)


@cache
def edge(B,K):
    """FP_rho beta(B+2rho,K)/rho and the subtracted Y constant."""
    if B<0 or K<=0:
        raise ArithmeticError("bad edge orders")
    if B==0:
        h = harmonic(K-1)
        return h*h+sum(Q(1,k*k) for k in range(1,K)), -h, Q(1,2)
    beta = Q(fac(B-1)*fac(K-1),fac(B+K-1))
    return 2*beta*(harmonic(B-1)-harmonic(B+K-1)), beta, Q(0)


def integer_row(row, scale):
    for k,c in row.items():
        m,r = divmod(scale,c.denominator)
        if r:
            raise ArithmeticError("inexact common denominator")
        yield k,c.numerator*m


def collapse(rows):
    """Take the Y constant after subtracting the l=0 edge modes."""
    ans = Counter()
    sub = Q()
    den = 2*lcm(*range(1,1+max(max(a,b) for q,u,v,a,b in rows)))
    for (q,u,v,a,b),tab in rows.items():
        arcs = {}
        for (A,r,i),c in tab.items():
            d = r+b-A
            if min(a,b)<=0 or not 0<=A<=a+b or min(r,d)<0 or not r+d:
                raise ArithmeticError("invalid wedge exponent")
            if A not in arcs:
                arcs[A] = tuple(integer_row(arc(a,b,A),den))
            for (k,h,j),w in arcs[A]:
                ans[q,u,v,i,r+k,h,j] += c*w
            if r==0 or d==0:
                B,K = (A,d) if r==0 else (a+b-A,r)
                w = Q(c*fac(u)*fac(v)*fac(q-u)*fac(q-v),fac(q+1)**2*(i+1))
                restore,constant,log = edge(B,K)
                sub += w*restore
                ans[-1,0,0,0,0,0,0] -= w*constant*den
                ans[-1,0,0,0,0,0,1] -= w*log*den
    return den,nonzero(ans),sub


@cache
def partial(q,u,v,i):
    """Photon and displacement moments, partial fractions in z=2*l.
    (0,j) is z^j, (p,j) for p>0 is (z+p)^(-j).
    """
    if min(u,v,i)<0 or max(u,v)>q:
        raise ValueError("unsupported photon moment")
    num = [Q(fac(u)*fac(v)*2**(v+1),fac(q+1)*2**(q-u))]
    for k in range(1,q-u+1):
        num = [x+2*k*y for x,y in zip([0]+num,num+[0])]
    poles = [2*j for j in range(q-v+1,q+2)]+[i+1]
    out = Counter()
    for p in poles:
        nxt = Counter()
        for j in reversed(range(len(num)-1)):
            num[j] -= num[j+1]*p
        if num:
            nxt[p,1] += num[0]
            num = num[1:]
        for (r,k),c in out.items():
            if k!=1:
                raise ArithmeticError("unexpected repeated pole")
            if r==p:
                nxt[p,2] += c
            else:
                nxt[r,1] += c/(p-r)
                nxt[p,1] -= c/(p-r)
        out = nxt
    for j,w in enumerate(num):
        out[0,j] += w
    return nonzero(out)


@cache
def polynomial(j):
    """(2R d/dR)^j 1/(1-R)."""
    if not j:
        return {(0,1):1}
    out = Counter()
    for (r,h),x in polynomial(j-1).items():
        out[r,h] += 2*r*x
        out[r+1,h+1] += 2*h*x
    return nonzero(out)


@cache
def photons(q,u,v,i):
    """Sum the moment times R^l in powers of sqrt R, 1/(1-R)
    and polylogarithms. Keep both parities until the final collection.
    """
    if q==-1:
        return {(0,0,0,0):Q(1)}
    out = Counter()
    for (s,k),w in partial(q,u,v,i).items():
        if s:
            for sign in (-1,1):
                out[-s,0,k,sign] += w*sign**s/2
            for j in range(s-2,0,-2):
                out[j-s,0,0,0] -= w/j**k
        else:
            for (p,h),x in polynomial(k).items():
                out[2*p,h,0,0] += x*w
    return nonzero(out)


def collect(rows):
    out = Counter()
    keys = {key[:4] for key in rows}
    den = lcm(*(c.denominator for key in keys for c in photons(*key).values()))
    table = {k:tuple(integer_row(photons(*k),den)) for k in keys}
    for (q,u,v,i,r,h,j),w in rows.items():
        for (e,m,k,sign),c in table[q,u,v,i]:
            out[2*r+e-1,h+m,j,k,sign] += c*w*2**(1+j)
    return den,nonzero(out)


def finite(n):
    """The projected finite part in basis 1, zeta(2), zeta(3)."""
    scale,rows = source(n)
    d,remaining,sub = collapse(rows)
    e,terms = collect(remaining)
    r,z2,z3 = evaluate(terms)
    den = d*e*scale
    return r/den+sub/scale, z2/den, z3/den


def restore(n, raw, one, two):
    """Check all interface cancellations before returning the ABAB row."""
    double,simple,_ = regulator(n,one,two)
    dp,_,a,b = projection(n,one,two)
    r,z2,z3 = raw
    if dp!=double or z2+b:
        raise ArithmeticError("failed regulator conversion")
    return double,simple,r+a,z3


if __name__=="__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n",type=int,nargs="?",default=2)
    n = cli.parse_args().n
    value = finite(n)
    answer = restore(n,value,*lower(n)[n][:2])
    print("arc FP",*value)
    print("raw ABAB",*answer)
