"""Convert the 4D ABAB finite part with the projective arc regulator.
Raw b^(2n) units, including the full trace. No three-loop integral input.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from functools import cache
from math import factorial
from subtraction import lower
from sunset import h, pair, K


@cache
def pair_coeff(i):
    return pair(i)-K if i==1 else pair(i)


def sunset(n):
    """Two endpoint polynomials with the common u(1-u) divisor omitted."""
    result = []
    for rank in (0,1):
        p = sum((8 if rank else 16)*(1-2*i*rank)*h(i)*pair_coeff(n-i)
                for i in range(n+1))
        if any(j or k for _,j,k in p):
            raise ArithmeticError("nonphysical sunset monomial")
        result.append(tuple(p.get((l,0,0),Q(0)) for l in range(n+1)))
    return result


def projection(n, one, two):
    """Return both arc poles, then the rational and zeta2 shifts to the FP."""
    if type(n) is not int or n<2:
        raise ValueError("expected an integer n >= 2")
    m = 2*n-2
    M = 2*(1-2*n)*h(n)*factorial(m)
    if M != 2*m*4**n*one[0] or two[0]*4**(n+1) != -3*M:
        raise ArithmeticError("lower-loop normalization")
    H, S = [Q(0)], [Q(0)]
    for i in range(1,2*n+1):
        S.append(S[-1]+2*H[-1]/i)
        H.append(H[-1]+Q(1,i))
    if (one[1], one[2]) != (one[0]*H[m-1], one[0]*S[m-1]/2):
        raise ArithmeticError("one-loop jet mismatch")
    triangle = 4**n*(16*two[2]-24*two[1]+4*two[0])
    parent = M*(22-13*S[m]+4*S[m-1]-15*H[m]+6*H[m-1])
    arc, regular = 0, 0
    for i,p in enumerate(sunset(n)):
        j = m-i
        if factorial(j)*p[0] != (8 if i==0 else -2)*M:
            raise ArithmeticError("wrong endpoint")
        v = p[0]*S[j]
        for l, a in enumerate(p[1:], 1):
            beta = Q(factorial(l-1)**2,factorial(2*l-1))
            regular += factorial(j)*a*beta
            v += a*beta*(2*(H[l-1]-H[2*l-1])-H[j])
        arc += factorial(j)*v
    return -24*M, -4*(M+regular), 4*(triangle+parent+arc), -104*M


def convert(n, one, two):
    """Add these two numbers in basis 1, zeta(2) to the arc finite part."""
    return projection(n, one, two)[2:]


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("limit", type=int, nargs="?", default=4)
    for n, data in lower(cli.parse_args().limit).items():
        print(n, *projection(n, *data[:2]))
