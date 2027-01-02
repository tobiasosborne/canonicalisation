"""Independent finite-dimensional oracle. Uses only Python's standard library.

Solve the Dirac equation on Taylor coefficients, with no phase exponential,
proper-time representation, trace pairing code or d-dimensional projection.
The Clifford basis uses e_i=i gamma_i so all calculations are real integers.
"""

from fractions import Fraction
from functools import cache
from itertools import product
from math import lcm, prod


@cache
def blade(j, d):
    bit = 1 << j
    return tuple((mask^bit, (-1)**((mask & (2*bit-1)).bit_count()))
                 for mask in range(1<<d))


def left(v, j, d):
    out = [0]*len(v)
    for (i,s),x in zip(blade(j,d),v):
        out[i] = s*x
    return out


def add_left(out, c, v, j, d):
    for (i,s),x in zip(blade(j,d),v):
        if x:
            out[i] += c*s*x


def diagonal(a, b):
    # Scalar part times tr 1. Each blade squares to (-1)^(r(r+1)/2).
    return 4*sum(x*y*(-1)**((i.bit_count()+1)//2)
                 for i,(x,y) in enumerate(zip(a,b)) if x and y)


def structure(a,b,c):
    return ((0,a,b,c), (-a,0,c,-b), (-b,-c,0,a), (-c,b,-a,0))


@cache
def indices(order):
    return [t for t in product(range(order+1),repeat=4) if sum(t)==order]


def unit(i, step, t):
    return t[:i]+(t[i]+step,)+t[i+1:]


def solve(k, J, order, common, rhs=None, mu=None):
    """Solve (1+e.k+e.x-u e.J.grad) X = rhs, u=i b/2.

    X[n,t] is scaled by common^(2n+|t|+depth), depth 1 or 2.
    RHS for depth two is one explicit vertex times the previous solution.
    """
    d = len(k)
    factor = common//(1+sum(x*x for x in k))
    output = {}
    for n in range(order+1):
        for degree in range(order-n+1):
            for t in indices(degree):
                val = [0]*(1<<d)
                if rhs is None:
                    val[0] = int(n==degree==0)
                else:
                    val = left(rhs[n,t],mu,d)
                for i,power in enumerate(t):
                    if power:
                        add_left(val,-1,output[n,unit(i,-1,t)],i,d)
                    if n:
                        grad = output[n-1,unit(i,1,t)]
                        for j in range(4):
                            if J[j][i]:
                                add_left(val,J[j][i]*(power+1),grad,j,d)
                res = val.copy()
                for j,a in enumerate(k):
                    if a:
                        add_left(res,-a,val,j,d)
                output[n,t] = [x*factor for x in res]
    return output


def pair(k,h,J,order,common):
    inner = solve(h,J,order,common)
    out = []
    for mu in range(len(k)):
        full = solve(k,J,order,common,inner,mu)
        out.append([full[n,(0,)*4] for n in range(order+1)])
    return out


def inverse_trace(label,ks,J,order):
    """Trace of the product of two independently inverted pairs."""
    d = len(ks[0])
    common = lcm(*(1+sum(x*x for x in k) for k in ks))
    one = pair(*ks[:2],J,order,common)
    two = pair(*ks[2:],J,order,common)
    total = 0
    for a,b,n in product(range(d),range(d),range(order+1)):
        i,j = (a,b) if label=='AABB' else (b,b)
        total += diagonal(left(one[i][n],a,d),left(two[j][order-n],b if label=='AABB' else a,d))
    return Fraction(total*(-1)**(order//2),2**order*common**(2*order+4))


def momenta(label,d):
    p = (1,2,-1,0,1,-1)[:d]
    q = (-2,1,1,-1,0,1)[:d]
    r = (0,-2,-1,1,1,0)[:d]
    x,y,z = [tuple(a+b for a,b in zip(p,h)) for h in (q,r,tuple(i+j for i,j in zip(q,r)))]
    ks = (x,p,y,p) if label=='AABB' else (x,z,y,p)
    ds = tuple(1+sum(a*a for a in k) for k in (p,x,y,z)) + (
        sum(a*a for a in q),sum(a*a for a in r))
    return ks,ds


def angular4(label,order):
    """Cube-symmetric cubature on the sphere of self-dual complex structures."""
    assert order in (0,2,4,6,8)
    ks,_ = momenta(label,4)
    axes = [(1,0,0),(0,1,0),(0,0,1)]
    diagonals = [(1,i,j) for i,j in product((-1,1),repeat=2)]
    def f(t):
        return inverse_trace(label,ks,structure(*t),order)
    if order<=4:
        return (Fraction(2,15)*sum(map(f,axes))
                + Fraction(3,20*3**(order//2))*sum(map(f,diagonals)))
    faces = [(1,i,0) for i in (-1,1)] + [(1,0,i) for i in (-1,1)] + [
        (0,1,i) for i in (-1,1)]
    if order==8:
        pyramid = [(2,i,j) for i,j in product((-1,1),repeat=2)]
        pyramid += [(1,2*i,j) for i,j in product((-1,1),repeat=2)]
        pyramid += [(1,i,2*j) for i,j in product((-1,1),repeat=2)]
        return (Fraction(6,105)*sum(map(f,axes))
                + Fraction(8,210*2**4)*sum(map(f,faces))
                - Fraction(3,140*3**4)*sum(map(f,diagonals))
                + Fraction(24,420*6**4)*sum(map(f,pyramid)))
    return (Fraction(10,105)*sum(map(f,axes))
            + Fraction(16,210*2**3)*sum(map(f,faces))
            + Fraction(9,140*3**3)*sum(map(f,diagonals)))


def two_planes(s,a):
    """Self-dual plus anti-self-dual matrix. Twice a unit plane if |s|=|a|=1."""
    x,y,z = a
    anti = ((0,x,y,z), (-x,0,-z,y), (-y,z,0,-x), (-z,-y,x,0))
    return tuple(tuple(u+v for u,v in zip(*rows)) for rows in zip(structure(*s),anti))


def plane4(label):
    """Average of the order-four trace over all oriented planes in d=4.

    J=(s+a)/2 with s,a independent and uniform on two unit spheres. Split the
    quartic trace by its degree in a. Odd degrees average to zero. The parts
    of degree (4,0) and (0,4) need the degree-four cubature, (2,2) the axes.
    """
    ks,_ = momenta(label,4)
    axes = [(1,0,0),(0,1,0),(0,0,1)]
    points = [(t,Fraction(2,15)) for t in axes]
    points += [((1,i,j),Fraction(3,20*9)) for i,j in product((-1,1),repeat=2)]
    zero = (0,0,0)
    @cache
    def f(s,a):
        return inverse_trace(label,ks,two_planes(s,a),4)
    total = sum(w*(f(t,zero)+f(zero,t)) for t,w in points)
    for s,a in product(axes,repeat=2):
        even = (f(s,a)+f(s,tuple(-x for x in a)))/2
        total += (even-f(s,zero)-f(zero,a))/9
    return total/2**4


def polynomial(coeffs,d):
    return sum(c*d**j for j,c in enumerate(coeffs))


def evaluate(terms,d,ds):
    return sum(Fraction(polynomial(t['num'],d),polynomial(t['den'],d))
               * prod(Fraction(x)**(-k) for x,k in zip(ds,t['powers']))
               for t in terms)


def unaveraged(table,ks,J):
    d = len(ks[0])
    @cache
    def dot(i,j,h):
        y = ks[j]
        for _ in range(h):
            y = [sum(a*b for a,b in zip(row,y)) for row in J]
        return sum(x*t for x,t in zip(ks[i],y))
    ds = [1+dot(i,i,0) for i in range(len(ks))]
    return sum(Fraction(c*d**deg, prod(v**n for v,n in zip(ds,powers)))
               *prod(dot(*edge) for edge in dots)
               for (deg,powers,dots),c in table.items())
