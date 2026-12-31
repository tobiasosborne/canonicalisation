"""Finite source for the mixed cut in the four-dimensional tensor algebra."""
import sys
from pathlib import Path
from collections import defaultdict
from functools import cache
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'background'))
from integrand import spin_trace, phase_step, nonzero
sys.path.pop(0)


# x0,x1,x2,x3,A,B,H,C,w,f^-1,g^-1,spherical derivative.
nil = (0,)*12
one = {nil:1}
def mono(i):
    return {nil[:i]+(1,)+nil[i+1:]:1}
x,y,h,c,A,B,H,C,w,f,g,D=map(mono,range(12))
xs=x,y,h,c
fs=f,g
ds=A,B,H,C

def add(p,*rows):
    out=defaultdict(int,p)
    for row in rows:
        for i,k in row.items():
            out[i]+=k
    return nonzero(out)

def times(k,p):
    return {i:k*v for i,v in p.items() if k*v}

def mul(p,*rows):
    for row in rows:
        out=defaultdict(int)
        for i,k in p.items():
            for j,v in row.items():
                out[tuple(map(int.__add__,i,j))]+=k*v
        p=nonzero(out)
    return p

def valid(i,slack=0):
    return (i[1]+i[2]-i[5]-i[6]<=slack and
            i[2]+i[3]-i[6]-i[7]<=slack)
def filt(p,slack=0):
    return {i:k for i,k in p.items() if valid(i,slack)}

@cache
def dot(i,j):
    if (i-j)%4==2:
        i,j=(i+1)%4,(j+1)%4
    return add(times(Q(1,2),add(ds[i],ds[j])),times(-1,one))

@cache
def wedge(pair,other):
    i,j=pair
    k,l=other
    return add(mul(dot(i,k),dot(j,l)),times(-1,mul(dot(i,l),dot(j,k))))

P=times(-2,mul(w,x,y,f))
R=times(-2,mul(w,h,c,g))
@cache
def sphere(js):
    if not js:
        return one
    j,*tail=js
    row=mul(P,wedge((0,1),j),sphere(tuple(tail)))
    for i,k in enumerate(tail):
        row=add(row,mul(wedge(j,k),sphere(tuple(tail[:i]+tail[i+1:]))))
    return times(2,mul(D,row))

@cache
def averaged(dots):
    rest=one
    js=()
    for i,j,z in dots:
        if z:
            js+=((i,j),)
        else:
            rest=mul(rest,dot(i,j))
    # angular generating function expanded through two powers of R
    return filt(mul(rest,add(sphere(js),mul(R,sphere(js+((2,3),))),
                            times(Q(1,2),mul(R,R,sphere(js+((2,3),(2,3))))))))

def normal(dots):
    return (-1)**sum(z//2 for _,_,z in dots),tuple((i,j,z%2) for i,j,z in dots)

def combine(rows):
    out=defaultdict(int)
    for (d,dots),a in rows.items():
        s,r=normal(dots)
        out[r]+=s*4**d*a
    return nonzero(out)

@cache
def contract(dots,pair):
    i=pair*2
    table=phase_step({(0,(0,)*4,dots):1},[(i,i+1)])
    return combine({(d,z):a for (d,powers,z),a in table.items()})

@cache
def means(dots):
    out={}
    for mask in product((0,1),repeat=2*len(dots)):
        z=one
        rest=[]
        for t,(a,b,q) in enumerate(dots):
            i,j=mask[2*t:2*t+2]
            z=mul(z,fs[a//2],fs[b//2])
            if i:
                z=times((-1)**(a+1),mul(z,w,xs[a^1]))
            if j:
                z=times((-1)**b,mul(z,w,xs[b^1]))
            a,b,q=a^i,b^j,q+i+j
            if a>b:
                z=times((-1)**q,z)
                a,b=b,a
            z=times((-1)**(q//2),z)
            rest.append((a,b,q%2))
        out=add(out,filt(mul(z,averaged(tuple(rest)))))
    return out

@cache
def wick(dots,pair=0):
    if pair==2:
        return means(dots)
    ret=wick(dots,pair+1)
    for rest,q in contract(dots,pair).items():
        ret=add(ret,times(Q(-1,2)*q,mul(w,fs[pair],wick(rest,pair+1))))
    return ret

def scalar():
    z=mul(f,f,g,g)
    for i,j,u in [(0,1,f),(2,3,g)]:
        k,l=xs[i],xs[j]
        v=times(-1,mul(w,w,k,l,u,add(mul(k,add(ds[i],times(-1,one))),
                                      mul(l,add(ds[j],times(-1,one))))))
        z=filt(mul(z,add(one,v,times(Q(1,2),mul(v,v)))),2)
    for k in (y,h,c):
        z=filt(mul(z,add(one,times(-1,mul(w,w,k,k)))),2)
    return z

@cache
def source():
    z={}
    for ts in product(range(4),repeat=4):
        if ts[1]+ts[2]>2 or ts[2]+ts[3]>2:
            continue
        d={(ts+(0,)*4+(sum(ts),0,0,0)):1}
        for dots,v in combine(spin_trace('ABAB',ts)).items():
            z=add(z,times(v,filt(mul(d,wick(dots)))))
    z=filt(mul(z,scalar()))
    return z

if __name__=='__main__':
    t=source()
    print(len(t))
    print(sorted(set((i[8], i[11]) for i in t)))
    print('min H',min(i[2]-i[6] for i in t))
