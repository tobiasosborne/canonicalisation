"""Exact endpoint constants on the unit interval, see bulk.md.
Each term is a power of x, 1-x or 1+x times at most two logarithms.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb


def binom(p,k):
    return comb(p,k) if p>=0 else (-1)**k*comb(k-p-1,k)


@cache
def decompose(p,h):
    """x^p/(1-x^2)^h in powers of the three linear factors.
    The keys (s,j) denote x^j for s=0 and (1-s*x)^j otherwise.
    """
    if h==0:
        return {(0,p):1}
    out = Counter()
    for j in range((-p+1)//2):
        out[0,p+2*j] += comb(h+j-1,j)
    for j in range((p-2*h)//2+1):
        out[0,p-2*h-2*j] += (-1)**h*comb(h+j-1,j)
    for j in range(h):
        v = sum(Q((-1)**k*binom(p,k)*comb(h+j-k-1,j-k),2**(h+j-k))
                for k in range(j+1))
        out[1,j-h] += v
        out[-1,j-h] += (-1)**(p%2)*v
    return {k:x for k,x in out.items() if x}


def letters(rows):
    out = Counter()
    for (p,h,j,k,sign),w in rows.items():
        for (s,q),c in decompose(p,h).items():
            out[s,q,j,k,sign] += w*c
    data = {k:Q(x) for k,x in out.items() if x}
    for s,q,j,k,sign in data:
        if j not in (0,1) or (k,sign) not in ((0,0),(1,-1),(1,1)):
            raise ArithmeticError("unsupported residual polylogarithm")
    return data


@cache
def divide(s,p,t):
    """Divide the primitive by one of the three linear factors."""
    if s==t:
        return {(s,p-1):Q(1)}
    # Let the denominator be b + a times the primitive's base.
    if s==0:
        b,a = 1,-t
    elif t==0:
        b,a = s,-s
    else:
        b,a = 2,-1
    out = Counter()
    if p>=0:
        for i in range(p):
            out[s,p-1-i] += Q(-b,a)**i/a
        out[t,-1] += Q(-b,a)**p
    else:
        for i in range(-p):
            out[s,p+i] += Q(-a,b)**i/b
        out[t,-1] += Q(-a,b)**(-p)
    return out


@cache
def boundary(s,p,j,k,sign):
    """Constant at 1 minus constant at 0 in basis 1,log 2.
    The numerator is log(x)^j times Li_1(sign*x)^k.
    """
    rational = log = Q()
    if j==0:
        if k==0 and (s!=0 or p==0):
            rational -= 1
        if k==1 and s==0 and p<0:
            rational -= Q(sign**(-p),-p)
    # At 1 let w=1-x. A pole needs Taylor degree -p in w.
    i = -p if s==1 else 0
    scale = Q(2)**p if s==-1 else 1
    if i<0 or (j and not i):
        return rational,log
    if k==0:
        rational += scale*(Q(-1,i) if j else int(i==0))
    elif sign==-1:
        if j:
            log += scale*Q(1,i)
            rational -= scale*sum(Q(1,2**r*r*(i-r)) for r in range(1,i))
        elif i:
            rational += scale*Q(1,i*2**i)
        else:
            log -= scale
    return rational,log


def simple(data):
    """Reduce higher powers by integration by parts in decreasing log degree."""
    terms = Counter(data)
    rational = log = Q()
    out = Counter()
    for weight in range(2,-1,-1):
        for (s,p,j,k,sign),w in list(terms.items()):
            if j+k!=weight or not w:
                continue
            if p==-1:
                out[s,j,k,sign] += w
                continue
            v = w/((p+1)*(-s if s else 1))
            a,b = boundary(s,p+1,j,k,sign)
            rational += a*v
            log += b*v
            if j:
                for (r,q),f in divide(s,p+1,0).items():
                    terms[r,q,0,k,sign] -= v*f
            if k:
                for (r,q),f in divide(s,p+1,sign).items():
                    terms[r,q,j,0,0] -= v*f*sign
    return rational,log,out


def evaluate(rows):
    """Reject residual periods outside the six elementary simple-pole cases."""
    r,log,c = simple(letters(rows))
    for s in (-1,0,1):
        if c[s,0,1,-1] or c[s,0,1,1]:
            raise ArithmeticError("unbalanced single logarithm")
    if log+c[-1,0,0,0]:
        raise ArithmeticError("residual log 2")
    if c[1,1,1,-1]+c[-1,1,1,1]:
        raise ArithmeticError("unbalanced mixed logarithms")
    z2 = -c[1,1,0,0]-Q(1,2)*c[-1,1,0,0]
    z3 = (-c[0,1,1,1]+Q(3,4)*c[0,1,1,-1]-c[1,1,1,1]
          +Q(1,8)*c[-1,1,1,-1]+Q(5,8)*c[1,1,1,-1])
    return r,z2,z3
