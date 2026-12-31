"""One crossed pairing in tangent times. No high-dimensional scalar shifts."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial as fac, lcm, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "series"), str(ROOT / "twoloop")]
from kernel import spin_routes, minors
from reduce import Table, x_to_ab, finish_a, sunset
from rational import F, ZERO
from mixed import reduce_mixed
from predictions import project
from diagonal import batch as sunset_table
del sys.path[:2]


def plus(a,b):
    return tuple(i+j for i,j in zip(a,b))


def conv(a,b,n):
    return [sum(x*y for x,y in zip(a[:i+1],reversed(b[:i+1]))) for i in range(n+1)]


def edge_rows(n):
    """At r=bt, rows indexed by ε-power and r-power, with a polynomial in t."""
    S = [Q(1,i+1) if i%2==0 else Q(0) for i in range(n+1)]
    inv, log = [Q(1)], [Q(0)]
    for i in range(1,n+1):
        inv.append(-sum(S[j]*inv[i-j] for j in range(1,i+1)))
        log.append(sum(j*S[j]*inv[i-j] for j in range(1,i+1))/i)
    unit = [Q(1)] + [Q(0)]*n
    logs = (unit, log, [v/2 for v in conv(log,log,n)])
    mass = [unit]
    for j in range(1,n//2+1):
        mass.append([-v/j for v in conv(mass[-1],[Q(0)]+S[1:],n)])
    out = {}
    for spin, spec in product(range(-2,3),range(2)):
        if spec and abs(spin)==1:
            continue
        spinor = unit[:]
        if abs(spin)==1:
            spinor[1] = Q(spin)
        if abs(spin)==2:
            for i in range(1,n+1):
                spinor[i] = Q(2*(spin//2)**i)
        if spec:
            spinor = conv(spinor,inv,n)
        for e,w in enumerate(logs):
            a = conv(spinor,w,n)
            rows = [[] for _ in range(n+1)]
            for j,m in enumerate(mass):
                for i,c in enumerate(conv(a,m,n)):
                    if c:
                        rows[i].append((i+j,c))
            out[spin,spec,e] = rows
    return out


@cache
def marks(sector,pairs):
    """A monomial is (field power, electron exponents, x and y powers)."""
    l = 4 if sector=="X" else 2
    table = Counter({(0,(0,)*l,0,0):1})
    for i,j,q in pairs:
        nxt = Counter()
        for w,g,sel in minors(sector,(i,j)):
            if g and not q:
                continue
            t = tuple(int(k not in sel and k!=i and k!=j) for k in range(l))
            for (r,ix,x,y),v in table.items():
                nxt[r+g,plus(ix,t),x+(l in sel),y+(l+1 in sel)] += w*q**g*v
        table = nxt
    return tuple((r,i,x,y,w) for (r,i,x,y),w in table.items() if w)


@cache
def traces(sector):
    rows = Counter()
    for (blocks,pairs),freq in spin_routes(sector).items():
        fall = [1,0,0]
        for j in range(blocks):
            fall = [-j*a-2*b for a,b in zip(fall,[0]+fall)]
        for spin,weight in freq.items():
            legs = tuple((w,int(any(i in (a,b) and not q for a,b,q in pairs)))
                         for i,w in enumerate(spin))
            for r,t,x,y,c in marks(sector,pairs):
                for e,v in enumerate(fall):
                    if v and not (e and r):
                        rows[len(pairs),r,legs,t,x,y,e] += weight*c*v
    return [(k,r,legs,t,x,y,e,Q(w,2**k))
            for (k,r,legs,t,x,y,e),w in rows.items() if w]


@cache
def representative(key):
    a,b,c,d,p,q = key
    return min((a,b,c,d,p,q),(b,c,d,a,q,p),(c,d,a,b,p,q),(d,a,b,c,q,p),
               (d,c,b,a,p,q),(c,b,a,d,q,p),(b,a,d,c,p,q),(a,d,c,b,q,p))


def split(n,length):
    if length==1:
        yield (n,)
    else:
        for i in range(n+1):
            for ix in split(n-i,length-1):
                yield (i,)+ix


def folded(sector):
    """Quotient the trace before Taylor expansion. Include the marked powers."""
    if sector=="two":
        yield from traces(sector)
        return
    rows = Counter()
    for k,r,legs,t,x,y,e,w in traces(sector):
        def orbit(sign):
            return representative(tuple((sign*s,v,m) for (s,v),m in zip(legs,t))+(x,y))
        normal,opposite = orbit(1),orbit(-1)
        key = min(normal,opposite)
        rows[k,r,key,e] += w*(-1)**(r*(opposite<normal))
    for (k,r,key,e),w in rows.items():
        if w:
            legs = tuple((s,v) for s,v,m in key[:4])
            t = tuple(m for s,v,m in key[:4])
            yield k,r,legs,t,key[4],key[5],e,w


def source(sector,n,edges,depth):
    """Four-dimensional bulk and the two boundary jets that can meet UV poles."""
    length = 4 if sector=="X" else 2
    groups = defaultdict(Counter)
    for k,r,legs,t,x,y,e,w in folded(sector):
        if r>2*n or e>depth:
            continue
        groups[r,legs,e][k,t,x,y] += w
    out = defaultdict(Counter)
    for (r,legs,e),terms in groups.items():
        for indices in split(2*n-r,length):
            num = sum(i!=0 for i in indices)
            if length==4:
                single = num==1
                pair = num==2 and any(indices[i] and indices[i-1] for i in range(4))
                keep = 0 if r else min(depth,2 if single else int(pair))
            else:
                keep = depth
            for total in range(e,keep+1):
                for es in split(total-e,length):
                    if any(j and not i for i,j in zip(indices,es)):
                        continue
                    data = [edges[s,v,j][i] for (s,v),i,j in zip(legs,indices,es)]
                    for monomial in product(*data):
                        ix,values = zip(*monomial)
                        coeff = prod(values)
                        for (k,t,x,y),w in terms.items():
                            key = plus(ix,t)+(x,y)
                            if length==4:
                                key = representative(key)
                            out[k,total][key] += w*coeff
    return {i:{k:v for k,v in row.items() if v} for i,row in out.items()}


def increment(ix,i,j):
    return ix[:i]+(ix[i]+j,)+ix[i+1:]


def adjoint(row,k,depth):
    """(k-ε)φ - δ + ψ, on the coefficient of exp(-Σt)."""
    out = [Counter() for _ in range(depth+1)]
    for e,poly in enumerate(row):
        for ix,w in poly.items():
            for i,m in enumerate(ix[:4]):
                w1 = -w if i%2 else w
                up = increment(ix,i,1)
                if k!=m:
                    out[e][up] += w1*(k-m)
                out[e][increment(ix,i,2)] += w1
                if e<depth:
                    out[e+1][up] -= w1
    return out


@cache
def contact(h,j,ix):
    """The photon boundary at rank h with j powers of C remaining."""
    a,b,c,d,p,q = ix
    if p and q:
        raise ValueError("two positive powers give a bulk term")
    if j:
        return sum(contact(h,j-1,representative(tuple(
            m+(i!=skip) for i,m in enumerate(ix[:4]))+(p,q))) for skip in range(4))
    m = p+q
    if q:
        a,b,c,d = b,c,d,a
    s,t = a+b+2,c+d+2
    return (Q(fac(m)*fac(h-m-1),fac(h-1))
            * Q(fac(a)*fac(b)*fac(c)*fac(d),fac(s-1)*fac(t-1))
            * Q(fac(s-m-1)*fac(t-m-1),fac(s+t-2*m-1))
            * fac(s+t-h-m-1))


def reduce_phase(k,n,rows):
    """Horner evaluation down the phase index, folding after pairs of derivatives."""
    h = k+2
    polynomial = Counter()
    boundary = Q()
    for j in range(n,0,-1):
        polynomial.update(rows[n-j].get((k,0),{}))
        depth = 2 if j==1 else 0
        terms = adjoint(adjoint([polynomial],k,depth),k,depth)
        scale = Q(1,2*j*(2*h+2*j-3))
        edge = -4*scale*(-1)**(j-1)*comb(h+j-2,j-1)
        for ix,w in polynomial.items():
            p,q = ix[-2:]
            if not w:
                continue
            if p and q:
                terms[0][ix[:4]+(p-1,q-1)] -= 4*p*q*w
            else:
                boundary += edge*w*contact(h+j-1,j-1,ix)
        nxt = []
        for term in terms:
            poly = Counter()
            for ix,w in term.items():
                if w:
                    poly[representative(ix)] += scale*w
            nxt.append(poly)
        polynomial = nxt[0]
    for e,target in enumerate(nxt):
        target.update(rows[n].get((k,e),{}))
    return boundary,nxt


def packed(rows):
    for key in set().union(*rows):
        weights = [row.get(key,0) for row in rows]
        if any(weights):
            scale = lcm(*(w.denominator for w in weights))
            coeffs = [int(w*scale) for w in weights]
            while not coeffs[-1]:
                coeffs.pop()
            yield key,F(coeffs,scale)


def lower(n,edges):
    table = source("two",n,edges,2)
    result = ZERO
    for k in range(2):
        for (i,j,x,y),w in packed([table.get((k,e),{}) for e in range(3)]):
            if x or y:
                raise ArithmeticError("unexpected two-loop photon mark")
            result += w.times(fac(i)*fac(j)*fac(k))*sunset(2+k,i+1,j+1,k+1)
    return result.series(1)


def crossed(n,rows):
    result = defaultdict(lambda:ZERO)
    boundary = Q()
    for k in range(3):
        value,polys = reduce_phase(k,n,rows)
        boundary += value
        def data():
            for (a,b,c,d,p,q),w in packed(polys):
                powers = a,b,c,d,k-p,k-q
                yield tuple(i+1 for i in powers),w.times(prod(map(fac,powers)))
        adjacent = Table()
        bubbles = Table()
        x_to_ab(k+2,data(),adjacent,bubbles)
        finish_a(k+2,adjacent,result)
        reduce_mixed(k+2,bubbles,result)
    raw = project(result)
    return raw[0],raw[1],raw[2]+boundary,raw[3]


def batch(nmax):
    """Raw Laurent data for 2..nmax, with Γ(1+ε)^3 divided out."""
    if type(nmax) is not int or nmax<2:
        raise ValueError("integer n≥2 required")
    exact = sunset_table(nmax)
    edges = edge_rows(2*nmax)
    rows = [source("X",n,edges,2) for n in range(nmax+1)]
    output = {}
    for n in range(2,nmax+1):
        surrogate = lower(n,edges)
        diff = [-16*4**n*v-surrogate.get(i,0) for i,v in enumerate(exact[n][1],-1)]
        if any(diff[:2]):
            raise ArithmeticError(f"unmatched sunset: {diff}")
        dp,sp,rat,z = crossed(n,rows)
        output[n] = dp,sp,rat-4*diff[2],z
    return output


if __name__=="__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n",type=int,nargs="?",default=3)
    for n,row in batch(cli.parse_args().n).items():
        print(n,*row)
