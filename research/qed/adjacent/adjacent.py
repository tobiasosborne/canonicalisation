"""One AABB pairing, Laurent coefficients through finite order, exact over Q.

Use the subtracted Dirac-level trace in README.md.  No diagrams, scalar
masters or six-variable graph polynomials are constructed here.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, factorial, lcm
from pathlib import Path
import sys


def bernoulli(limit):
    b = [Q(1)]
    for k in range(1,limit+1):
        b.append(-sum(comb(k+1,i)*b[i] for i in range(k))/(k+1))
    return b


# w=x/(1+x), L=-log(1-w). Polynomials keyed by (w exponent, L exponent).
def add(dest, src, scale=1, shift=0):
    if scale:
        for (i,j), c in src.items():
            key = i+shift,j
            v = dest.get(key,0) + c*scale
            if v:
                dest[key] = v
            elif key in dest:
                del dest[key]
    return dest


def over_x(a):
    return add(add({},a,shift=-1),a,-1)


def integrals(limit):
    """I[k,i]=integral_0^1 lambda^i / (1+lambda*x)^k d lambda."""
    prev = [over_x({(0,1):Q(1)})]
    for i in (1,2):
        prev.append(over_x(add({(0,0):Q(1,i)},prev[-1],-1)))
    yield prev
    for k in range(2,limit+1):
        edge = {(p,0):Q((-1)**p*comb(k-1,p),1-k) for p in range(k)}
        first = edge.copy()
        first.pop((0,0))
        prev = [over_x(first)] + [over_x(add(edge.copy(),r,Q(i,k-1))) for i,r in enumerate(prev,1)]
        yield prev


def blocks(limit,b):
    """Rational coefficients (a,d,v) of one self-energy as series in h."""
    a = {(0,0):Q(6), (-1,1):Q(-4)}
    v = {(0,0):Q(2), (-1,0):Q(-1), (-2,1):Q(1), (-1,1):Q(-2)}
    yield a,a,v
    fact = [factorial(i) for i in range(limit+2)]
    p = [(1-i)*b[i]/fact[i] for i in range(limit+1)]
    q = [((2-i)*p[i]-(p[i-1] if i else 0))/2 for i in range(limit+1)]
    for k,row in enumerate(integrals(limit),1):
        a,v = {},{}
        d = add({},row[0],4*fact[k-1]*(p[k]+Q(k==2,2)))
        for i,r in enumerate(row):
            t = Q((-1)**i*fact[k-1],fact[i])
            if i <= k:
                add(a,r,4*t*p[k-i])
            if i:
                add(v,r,-2*t*q[k+1-i])
        yield a,d,v


def product(dest, left, right, scale):
    for (i,j), c in left.items():
        factor = c*scale
        for (p,l), d in right.items():
            key = i+p,j+l
            dest[key] = dest.get(key,0) + factor*d


def traces(limit,b):
    """Rows of F and a(0)^2. Use a common scale to multiply integers."""
    inputs = list(blocks(limit,b))
    scale = lcm(*(c.denominator for triple in inputs for r in triple for c in r.values()))
    rows, zero = [], []
    for k,abc in enumerate(inputs):
        a,d,v = ({i:c.numerator*(scale//c.denominator) for i,c in r.items()} for r in abc)
        tr = add(a.copy(),d)
        tr = add(add(tr.copy(),tr,-1,1),v,2,1)
        rows.append((a,d,v,tr))
        zero.append(Q(2) if k == 0 else 4*b[k]/k)
    for k in range(limit+1):
        square,ad,vv = {},{},{}
        for i in range(k+1):
            j = k-i
            product(ad,rows[i][0],rows[j][1],-2)
            if i <= j:
                mult = 1 if i == j else 2
                product(square,rows[i][3],rows[j][3],mult)
                product(vv,rows[i][2],rows[j][2],-2*mult)
        f = add(add(add(square,ad),ad,-1,1),vv,1,1)
        yield ({i:Q(c,scale**2) for i,c in f.items() if c},
               sum(zero[i]*zero[k-i] for i in range(k+1)))


def divide(a):
    """Exact Laurent polynomial division by 1-w, checking the remainder."""
    out = {}
    lo = min((i for i,j in a),default=0)
    hi = max((i for i,j in a),default=0)
    for j in range(3):
        value = 0
        for i in range(lo,hi+1):
            value += a.get((i,j),0)
            if value:
                out[i,j] = value
        if value:
            raise ArithmeticError(f"inexact division at L^{j}")
    return out


def evaluate_at_one(a):
    out = [Q(0)]*3
    for (i,j),c in a.items():
        out[j] += c
    return tuple(out)


def moment(m,j,H,H2):
    """Constant at the lower cutoff of ∫w^m L^j dw, basis 1,ζ(2),ζ(3)."""
    if m >= 0:
        q = m+1
        return (Q(1),H[q],H[q]**2+H2[q])[j]/q,0,0
    if m == -1:
        return 0,int(j==1),2*int(j==2)
    q = -m-1
    h = H[q-1]
    return ((Q(-1), H[q]-2*h, 2*h*H[q]-3*(h*h-H2[q-1]))[j]/q,
            Q(2*int(j==2),q),0)


def radial(g,tad,H,H2):
    h = divide(g)
    tail = evaluate_at_one(h)
    if tail != (-17*tad,9*tad,0):
        raise ArithmeticError(f"wrong UV tail: {tail}, expected {(-17*tad,9*tad,0)}")
    integ = divide(add(h.copy(),{(0,j):v for j,v in enumerate(tail)},-1))
    ans = [Q(0)]*3
    for (m,j),c in integ.items():
        for l,v in enumerate(moment(m,j,H,H2)):
            ans[l] += 2*c*v
    if ans[1:] != [0,32]:
        raise ArithmeticError(f"unexpected periods: {ans}")
    return ans[0],ans[2]


def boundary(g,limit,H):
    """Odd Taylor coefficients in x around zero for Euler–Maclaurin."""
    coeff = {}
    for (m,j),c in g.items():
        if j == 0:
            coeff[m] = coeff.get(m,0)+c
        else:
            for i in range(j,limit-m+1):
                t = Q(1,i) if j==1 else 2*H[i-1]/i
                coeff[m+i] = coeff.get(m+i,0)+c*t
    if any(v for i,v in coeff.items() if i<0):
        raise ArithmeticError("pole at level zero")
    for p in range(1,limit+1,2):
        yield sum((-1)**(p-i)*comb(p-1,i-1)*coeff.get(i,0) for i in range(1,p+1))


def multiply(a,b):
    x,y,z = a
    u,v,w = b
    return x*u,x*v+y*u,x*w+y*v+z*u


def regulator(n,one,two):
    """Remaining Laurent triples after the 4D finite-part integral."""
    p = 4-4*n
    m = multiply((p,-2,0),one)
    r = multiply((12-18*p,61,Q(153,2)),m)
    s = multiply((48*p-32,-192,0),two)
    return -2*m[0], tuple(a+b for a,b in zip(r,s))


def batch(nmax,lower=None):
    """Raw AABB for every n=2..nmax, in b^(2n) units, normalized by Γ^3."""
    if type(nmax) is not int or nmax < 2:
        raise ValueError("need integer n >= 2")
    if lower is None:
        sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'twoloop'))
        try:
            from diagonal import batch as sunset
            lower = sunset(nmax)
        finally:
            sys.path.pop(0)
    limit = 2*nmax
    b = bernoulli(limit)
    H,H2 = [Q(0)],[Q(0)]
    for i in range(1,2*limit+10):
        H.append(H[-1]+Q(1,i))
        H2.append(H2[-1]+Q(1,i*i))
    edges = [Q(0)]*(limit+1)
    previous = {}
    out = {}
    for k,(f,zero2) in enumerate(traces(limit,b)):
        if k%2 == 0:
            if k+2 <= limit:
                edges[k+2] += zero2
            # At k=0 and 2, x F_k can have polynomial growth at infinity.
            # Only Taylor data is needed from them.
            if k<4:
                g = add({},previous)
                for (p,j),val in f.items():
                    for i in range(p+1,limit+1):
                        g[i,j] = g.get((i,j),0)+val
            else:
                g = add(add({},divide(f),shift=1),previous)
                n = k//2
                tad,(double,simple,finite) = regulator(n,*lower[n][:2])
                rat,z3 = radial(g,tad,H,H2)
                out[n] = tuple(4**n*v for v in (double,simple,finite+rat+edges[k],z3))
            for j,c in enumerate(boundary(g,limit-k-1,H),1):
                edges[k+2*j] -= b[2*j]*c/j
        previous = f
    return out


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n",type=int,nargs="?",default=5)
    for n,row in batch(cli.parse_args().n).items():
        print(n,*row)
