"""Independent homogeneous-threshold projection of the adjacent G channel."""
from collections import defaultdict
from functools import cache
from math import factorial

from rational import ONE, ZERO
from reduce import Table, finish_a, gamma, assemble
from moments import expand
from predictions import BLIND


@cache
def cuts(H,a,e):
    """Expand projected F_{a,e} in the basis of F_{r,1} at fixed h."""
    if e == 1:
        return {a:ONE}
    q = ONE.over(e-1).over(e-H,1)
    result = defaultdict(lambda:ZERO)
    for k,w in ((a+1,q.times(a).times(a+1-H,1)), (a+2,q.times(-a*(a+1)))):
        for i,x in cuts(H,k,e-1).items():
            result[i] += w*x
    return dict(result)


@cache
def double_branch(H,a,b,c):
    """The beta integral of two threshold pieces, omitting G and Gamma(1+ε)^3."""
    return (gamma(H-1,-1)*gamma(H-1,-1)*gamma(a+2-2*H,2)*gamma(c+2-2*H,2)
            *gamma(H,-1,-1)*gamma(2-H,1)*gamma(a+b+c+2-3*H,3)
            *gamma(a+b+c+4-4*H,4,-1)).over(factorial(a-1)*factorial(c-1))


def weight(H,a,b,c,e,f):
    return sum((x*y*double_branch(H,i,b,j)
                for i,x in cuts(H,a,e).items() for j,y in cuts(H,c,f).items()),ZERO)


def check():
    count = 0
    data = expand("A",2,integrated=True)
    for shift in range(5):
        h = 2+shift
        for indices,_ in assemble("A",data,shift):
            a,b,c,e,f = indices
            t = Table()
            t.push(b+e,indices,ONE)
            channels = defaultdict(lambda:ZERO)
            finish_a(h,t,channels)
            if channels["G"] + weight(h,*indices).times(-1):
                raise ArithmeticError((h,indices))
            count += 1
    print(count,"individual adjacent G channels agree identically in epsilon.")
    for n, rows in BLIND.items():
        raw = int(rows["A"].split()[-1])
        if raw != 32*4**n:
            raise ArithmeticError("wrong adjacent zeta(3) multiplier")


if __name__ == "__main__":
    check()
