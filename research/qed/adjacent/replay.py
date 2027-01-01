"""Independent finite-field check of the saved rational rows.

No calls to adjacent.py.  Uses the same lower-loop input and the analytic
Dirac-pair formula.  This is evidence modulo 65537, not rational equality.
"""
from fractions import Fraction
from functools import cache
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "twoloop"))
from diagonal import batch as sunset

P, COUNT, K = 65537, 256, 100
SUPPORT = range(-K-4, K+3)


@cache
def inv(n):
    return pow(n, -1, P)


def mod(v):
    return v.numerator * inv(v.denominator) % P


def kernels():
    """Divide by ((exp z - 1)/z)^2 or ^3 directly."""
    facts = [factorial(i) % P for i in range(K+3)]
    def divide(row):
        out = []
        for i, t in enumerate(row):
            out.append((t-sum(u*inv(facts[i-j+1]) for j,u in enumerate(out))) % P)
        return out
    exp = [inv(v) for v in facts[:-1]]
    bern = divide([1]+[0]*K)
    p = divide(divide(exp))
    q = divide(p)
    rows = []
    for k in range(1,K+1):
        a, v = [], []
        for i in range(k+2):
            c = facts[k-1]*(-1)**i*inv(facts[i])
            a.append(4*c*p[k-i] % P if i<=k else 0)
            v.append(-2*c*q[k+1-i] % P if i else 0)
        d = 4*facts[k-1]*sum(p[k-j]*exp[j] for j in range(0,k+1,2))
        rows.append((a,d % P,v))
    return rows, [t*f % P for t,f in zip(bern,facts)]


def trace(w,L,rows):
    """Fixed denominator power, raise the numerator with a fresh seed
    at the singular pivot. Then multiply two explicit 2 by 2 matrices."""
    u = (1-w) % P
    x = w*inv(u) % P
    r = inv(x)
    a = d = (6 - 4*L*inv(w)) % P
    v = (1 - r + (r*r-1)*L) % P
    left, right, top, bottom = [], [], [], []
    special, edge = L, 1
    for k in range(K+1):
        if k:
            pa,pd,pv = rows[k-1]
            I = []
            for i in range(k+2):
                if i == k-1:
                    I.append(special*pow(r,k,P) % P)
                else:
                    diff = edge - (i*I[-1] if i else 1)
                    I.append(diff*r*inv(i+1-k) % P)
            special = (special - pow(w,k,P)*inv(k)) % P
            edge = edge*u % P
            a = sum(c*t for c,t in zip(pa,I)) % P
            d = pd*I[0] % P
            v = sum(c*t for c,t in zip(pv,I)) % P
        left.append((a+x*v)*u % P)
        right.append((d+x*v)*u % P)
        top.append(x*(a-v)*u % P)
        bottom.append((v-d)*u % P)
    return [sum(left[i]*left[k-i]+right[i]*right[k-i]+2*top[i]*bottom[k-i]
                for i in range(k+1)) % P for k in range(K+1)]


def interpolate(rows):
    """Independent evaluations at 256 points recover each Laurent row."""
    points = [pow(3,256*j+1,P) for j in range(COUNT)]
    if 1 in points or len(SUPPORT)>COUNT or not all(
            sum(pow(w,m,P) for w in points) % P == 0
            for m in range(1-COUNT,COUNT) if m):
        raise ArithmeticError("grid")
    coeff = [[[0]*3 for _ in SUPPORT] for _ in range(K+1)]
    for w in points:
        f,up,down = (trace(w,L,rows) for L in (0,1,-1))
        weights = [pow(w,-m,P)*inv(COUNT) % P for m in SUPPORT]
        for k in range(K+1):
            a = f[k]
            b = (up[k]-down[k])*inv(2) % P
            c = ((up[k]+down[k])*inv(2)-a) % P
            for z,t in zip(coeff[k],weights):
                z[0] += a*t
                z[1] += b*t
                z[2] += c*t
    return coeff


def weights():
    """Upper and lower cutoff constant terms from integration by parts."""
    lo, hi = min(SUPPORT),max(SUPPORT)+1
    J = {}
    for j in range(3):
        J[0,-1,j] = 0  # all rational parts vanish there
        for m in range(lo,hi+1):
            n = m+1
            if not n:
                continue
            c = 0
            if n<0 and j:
                c = inv(-n) if j==1 else sum(inv(i*(-n-i)) for i in range(1,-n))
            s = (sum(J[0,i,j-1] for i in range(min(n,0),max(n,0))) if j else 0)
            J[0,m,j] = (int(j==0)-c+(j*s if n>0 else -j*s))*inv(n) % P
        for p in (1,2,3):
            J[p,0,j] = 0 if p==1 else factorial(j)*pow(1-p,-1-j,P) % P
            for m in range(hi):
                J[p,m+1,j] = (J[p,m,j]-J[p-1,m,j]) % P
            for m in range(-1,lo-1,-1):
                J[p,m,j] = (J[p,m+1,j]+J[p-1,m,j]) % P
    # j! times the jth coefficient of binom(s-m, r-m).
    endpoint = {}
    for m in SUPPORT:
        a,b,c = 1,0,0
        for r in range(min(0,m),K+1):
            endpoint[m,r] = (a,b,2*c) if r>=m else (0,0,0)
            if r>=m:
                t = inv(r+1-m)
                a,b,c = -r*a*t % P,(a-r*b)*t % P,(b-r*c)*t % P
    return J,endpoint


def restore(n,lower):
    """Before the last simplification, using the separate tail."""
    one,two,_ = lower[n]
    p = 4-4*n
    a,b,c = map(mod,one)
    u,v,w = map(mod,two)
    t = (-2*p*a,4*a-2*p*b,4*b-2*p*c)
    result = []
    for i in range(3):
        coef = (48*p-32)*(u,v,w)[i] - 192*(0,u,v)[i]
        coef += (9*p-15)*t[i] - 18*(0,t[0],t[1])[i]
        coef += 9*t[i] - 25*inv(2)*(0,t[0],t[1])[i] - 153*inv(4)*(0,0,t[0])[i]
        result.append(coef % P)
    return result


def compute():
    kernels_at_k, bern = kernels()
    f = interpolate(kernels_at_k)
    J,e = weights()
    lower = sunset(K//2)
    zero = [2]+[sum(c*inv(i+1) for i,c in enumerate(a)) % P for a,_,_ in kernels_at_k]
    for n in range(2,K//2+1):
        k = 2*n
        value = sum(zero[i]*zero[k-2-i] for i in range(k-1))
        for m,u,v in zip(SUPPORT,f[k],f[k-1]):
            value += 2*sum(u[j]*J[3,m+1,j]+v[j]*J[2,m,j] for j in range(3))
        for l in range(1,n+1):
            r = k-2*l
            term = 0
            for i,m in enumerate(SUPPORT):
                u,v = f[r][i],f[r-1][i] if r else (0,0,0)
                c,d = e[m,2*l-2],e[m,2*l-1]
                term += sum(u[j]*c[j]+v[j]*d[j] for j in range(3))
            value -= bern[2*l]*inv(l)*(term % P)
        a,b,c = restore(n,lower)
        yield n,[4**n*t % P for t in (a,b,c+value)]


def verify(lines, computed):
    if len(lines) != K//2-1 or len(computed) != len(lines):
        raise ValueError("incomplete input")
    for n,line in enumerate(lines,2):
        fields = line.split()
        if len(fields)!=5 or fields[0]!=str(n) or fields[-1]!=str(32*4**n):
            raise ValueError(f"invalid row at n={n}")
        if computed[n] != [mod(Fraction(s)) for s in fields[1:-1]]:
            raise ArithmeticError(f"modular replay mismatch at n={n}")


if __name__ == "__main__":
    table = (HERE / "bare.txt").read_text().splitlines()
    result = dict(compute())
    verify(table,result)
    fields = table[-1].split()
    fields[3] = str(Fraction(fields[3])+1)
    try:
        verify(table[:-1]+[" ".join(fields)],result)
    except ArithmeticError:
        pass
    else:
        raise AssertionError("altered hundred-photon finite part accepted")
    print("AABB rational replay through n=50 modulo",P)
