"""Generate the three-coordinate polynomial data for simplex.cpp."""
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from math import factorial as fac, lcm, prod
import sys
import exchange as ref

# Monomial order b, t1, t2, t3. t0 = 1-t1-t2-t3.
ONE = {(0,0,0,0):1}
FIELD = {(1,0,0,0):1}
def add(*args):
    a = Counter()
    for row in args:
        a.update(row)
    return {i:v for i,v in a.items() if v}


def mul(*args):
    a = ONE
    for row in args:
        if isinstance(row,int):
            a = {i:x*row for i,x in a.items()}
        else:
            c = Counter()
            for (p,i,j,k),v in a.items():
                for (q,l,m,n),w in row.items():
                    c[p+q,i+l,j+m,k+n] += v*w
            a = {i:v for i,v in c.items() if v}
    return a


T = [None]+[{tuple(int(i==j) for j in range(4)):1} for i in range(1,4)]
T[0] = add(ONE,mul(-1,add(*T[1:])))
R = [mul(FIELD,t) for t in T]
DEN = [add(ONE,mul(-1,r,r)) for r in R]
SHIFT = [mul(*(d for j,d in enumerate(DEN) if i!=j)) for i in range(4)]
FLOW = add(*(mul(t,v) for t,v in zip(T,SHIFT)))
DIFF = add(FLOW,mul(-1,SHIFT[0]))


def kernels(k):
    """Clear the common spin poles at zero, one or two edges."""
    selected = ((0,2),(0,),())[k]
    den = mul(*(DEN[i] for i in selected))
    heads = defaultdict(Counter)
    for rank,r,legs,t,p,q,e,w in ref.folded('X'):
        if rank!=k or e:
            continue
        if w.denominator!=1 or p>q:
            raise ArithmeticError("unexpected physical route")
        a = mul(w.numerator,*([FIELD]*r))
        for i,((s,v),m) in enumerate(zip(legs,t)):
            if v or (abs(s)==2)!=(i in selected):
                raise ArithmeticError("unexpected spin poles")
            a = mul(a,*([T[i]]*m))
            if s:
                a = mul(a,*([add(ONE,mul(s//abs(s),R[i]))]*abs(s)))
        heads[p,q].update(a)
    if any(w and min(i,j,l)==0 for (_,i,j,l),w in heads.get((2,2),{}).items()):
        raise ArithmeticError("lost two-photon support")
    return den,heads


def primes_scale(n):
    return prod(p**(2*n//(p-1)) for p in range(3,2*n+2,2)
                if all(p%d for d in range(2,p)))


def mass(n,k):
    """Univariate vertex seed (atanh(w)/w)^(-M)."""
    M = 2*n-k
    row = [Q(1)]
    for i in range(1,n+1):
        row.append(-sum(Q(i+(M-1)*j,2*j+1)*row[i-j] for j in range(1,i+1))/i)
    scale = primes_scale(n)
    if any(scale%x.denominator for x in row):
        raise ArithmeticError("seed scale is not integral")
    return scale,[int(scale*v) for v in row]


def encode(row):
    data = [(r//2,i,j,l,c) for (r,i,j,l),c in row.items() if c and r%2==0]
    yield str(len(data))
    for ix in data:
        yield ' '.join(map(str,ix))


def inputs(n,k):
    if type(n)!=int or n<2 or type(k)!=int or not 0<=k<=2:
        raise ValueError("expected integer n ≥ 2 and k = 0,1,2")
    den,heads = kernels(k)
    scale,seed = mass(n,k)
    yield f"{n} {k} {scale}"
    yield ' '.join(map(str,seed))
    for row in [FLOW,DIFF,add(ONE,mul(-1,den))]:
        yield from encode(row)
    for p in range(k+1):
        for q in range(p,k+1):
            yield from encode(heads[p,q])


def inputs_text(n,k):
    return '\n'.join(inputs(n,k))+'\n'


def truncated(a,b,n=3):
    return [sum(a[i-j]*b[j] for j in range(i+1)) for i in range(n)]


@cache
def rising(index,slope):
    """Γ(index+slope ε)/Γ(1+slope ε) through quadratic order, index positive."""
    if index==1:
        return (1,0,0)
    if index<=0:
        raise ValueError("positive index required")
    x,y,z = rising(index-1,slope)
    return (x*(index-1),y*(index-1)+slope*x,z*(index-1)+slope*y)


def pole_rows(k,length):
    """Put all active edges at 1 or (1,2). Inspect only unsuppressed faces."""
    rows = Counter()
    for rank,r,legs,t,x,y,e,w in ref.folded('X'):
        if rank!=k or r or e>3-length:
            continue
        for off in range(4):
            a,b,c,d=t[off:]+t[:off]
            p,q=(y,x) if off%2 else (x,y)
            if a+d+1-q>0 and (length==2 or
                              (c+d+1-p>0 and a+c+d+1-p-q>0)):
                continue
            active=tuple(legs[(j+off)%4] for j in range(1,length+1))
            rows[active,(a,b,c,d),p,q,e]+=w
    return rows


def pair_series(n,left,right,edges,depth):
    """Group each product by the two active electron exponents only once."""
    out=defaultdict(Counter)
    if right is None:
        for i in range(depth+1):
            for m,w in edges[left+(i,)][2*n]:
                out[i][m,0]+=w
    else:
        for i in range(depth+1):
            for j in range(depth+1-i):
                v=edges[left+(i,)]
                w=edges[right+(j,)]
                row=out[i+j]
                for r in range(1,2*n):
                    for a,x in v[r]:
                        for b,y in w[2*n-r]:
                            row[a,b]+=x*y
    return out


def residual(n,k,edges):
    result = defaultdict(Counter)
    for length in (1,2):
        terms = defaultdict(list)
        for (legs,t,p,q,e),w in pole_rows(k,length).items():
            if w:
                terms[legs].append((t,p,q,e,w))
        for legs,group in terms.items():
            data=pair_series(n,legs[0],legs[1] if length==2 else None,
                             edges,3-length)
            for (a,b,c,d),p,q,e,w in group:
                for i,row in data.items():
                    if e+i>3-length:
                        continue
                    for (u,v),z in row.items():
                        g=rising(a+b+c+d+u+v-k-p-q,3)
                        for degree in range(max(1,e+i),4-length):
                            result[degree][a,b+u,c+v,d,p,q]+=w*z*g[degree-e-i]
    answer=defaultdict(Counter)
    for e,poly in result.items():
        for (a,b,c,d,p,q),w in poly.items():
            for (_,i,j,l),v in mul(*([T[0]]*a)).items():
                ix=(b+i,c+j,d+l,p,q) if p<=q else (d+l,c+j,b+i,q,p)
                answer[ix][e]+=v*w
    return {i:(z[1],z[2]) for i,z in answer.items() if z[1] or z[2]}


def edge_text(n,k,edges):
    data=residual(n,k,edges)
    scale=lcm(*(x.denominator for pair in data.values() for x in pair))
    yield f"{scale} {len(data)}"
    for key,(a,b) in data.items():
        yield ' '.join(map(str,(*key,int(a*scale),int(b*scale))))


def fast_lower(n,edges):
    """Surrogate sunset through ε. The two endpoints have a simple pole."""
    sums=[Q(0)]*3
    table=ref.source("two",n,edges,2)
    for k in (0,1):
        for a,b,x,y in set().union(*(table[k,e].keys() for e in range(3))):
            if x or y: raise ArithmeticError("unexpected two-loop mark")
            degree = int(bool(a and b))
            num = [table[k,e].get((a,b,0,0),0)*fac(k) for e in range(3)]
            num = truncated(num,rising(max(a,1),1))
            num = truncated(num,rising(max(b,1),1))
            for i,j in ([(i,-1) for i in range(1,k+2)] +
                        [(i,2) for i in range(a+b-1-k,a+b)]):
                for t in range(3-degree):
                    num[t]=Q(num[t]-(j*num[t-1] if t else 0),i)
            for i in range(3-degree):
                sums[degree+i]+=num[i]
    return sums


def lower_difference(n,edges,lower):
    true = [-16*4**n*v for v in lower[n][1]]
    surrogate=fast_lower(n,edges)
    if true[:2]!=surrogate[:2]:
        raise ArithmeticError(f"unmatched sunset: {true}, {surrogate}")
    return -4*(true[2]-surrogate[2])


if __name__=="__main__":
    n,k=map(int,sys.argv[1:])
    print(inputs_text(n,k),end='')
    print(*edge_text(n,k,ref.edge_rows(2*n)),sep='\n')
