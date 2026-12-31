"""Exact checks for the weak-field vacuum family. Run with python3 -B."""

from collections import defaultdict
from fractions import Fraction as Q
import json
from math import comb, factorial
from pathlib import Path

import angular
import generate
import integrand
import oracle


def in_epsilon(poly):
    values = [0]*len(poly)
    for i,c in enumerate(poly):
        for j in range(i+1):
            values[j] += c*comb(i,j)*4**(i-j)*(-2)**j
    return tuple(values)


def sunset(term, frozen=False):
    """I(a,b,c)/Gamma(1+epsilon)^2 through finite part, no IBP data."""
    a,b,u,v,c,r = term['powers']
    assert u==v==r==0
    if a<=0 or b<=0:
        return {}
    numerator = in_epsilon(term['num'])
    denominator = in_epsilon(term['den'])
    if frozen:  # Incorrectly freeze trace and angular coefficients at d=4.
        numerator, denominator = numerator[:1], denominator[:1]
    if not any(numerator):
        return {}
    denominator = angular.scale(denominator,factorial(a-1)*factorial(b-1))
    for base,slope,delta in ((2,-1,-c),(1,1,a+c-3),(1,1,b+c-3),
                             (a+b+2*c-4,2,-c)):
        for i in range(min(0,delta),max(0,delta)):
            if delta<0:
                denominator = angular.times(denominator,(base+i,slope))
            else:
                numerator = angular.times(numerator,(base+i,slope))
    shift = 0
    while denominator[0]==0:
        denominator = denominator[1:]
        shift -= 1
    out = {}
    for h in range(shift,1):
        rem = numerator[h-shift] if h-shift<len(numerator) else 0
        for j in range(1,len(denominator)):
            rem -= denominator[j]*out.get(h-j,0)
        out[h] = Q(rem,denominator[0])
    return out


def two_loop(n, frozen=False):
    terms = generate.generate(n,('AA',))['AA']
    bare = defaultdict(int)
    for t in terms:
        for i,v in sunset(t,frozen).items():
            bare[i] -= v/16
    assert all(not v for i,v in bare.items() if i < -1)
    # (x coth x)^2 at b^(2n), for the one-loop insertion.
    spin = {2:Q(1,15),3:-Q(2,189)}[n]
    degree = 2*n-3
    scale = spin*factorial(degree)
    harmonic = sum(Q(1,j) for j in range(1,degree+1))
    pole = -Q(3,4)*(4-4*n)*scale
    finite = pole*(harmonic+Q(4,3)) + Q(3,2)*scale
    return (bare[-1],bare[0]), (bare[-1]+pole,bare[0]+finite)


def verify():
    for n,expected in ((2,Q(5,12)),(3,-Q(7,15))):
        bare, matched = two_loop(n)
        print(f'two-loop b^{2*n}: bare {bare}, after mass insertion {matched}', flush=True)
        assert matched==(0,expected)
    assert two_loop(2,True)[1] != (0,Q(5,12))
    path = Path(__file__).with_name('z2.json')
    data = json.loads(path.read_text())
    assert tuple(data)==('AABB','ABAB')
    for label,terms in data.items():
        table = integrand.dressed(label,4)
        assert terms == list(generate.project(table,label,4))
        ks,ds = oracle.momenta(label,4)
        total = oracle.evaluate(terms,4,ds)*ds[4]*ds[5]
        assert total == oracle.angular4(label,4)
        # Exact second sample with spectator momenta and photon indices.
        ks,_ = oracle.momenta(label,6)
        J = oracle.structure(1,0,0)
        checked = oracle.inverse_trace(label,ks,J,4)
        assert checked == oracle.unaveraged(table,ks,J)
        no_phase = integrand.dressed(label,4,pairs=())
        assert checked != oracle.unaveraged(no_phase,ks,J)
        assert not any(t['powers'][3]>0 for t in terms if label=='AABB')
        print(f'{label}: {len(table)} trace terms, {len(terms)} integrals; '
              f'd=4 {total}, d=6 {checked}', flush=True)
    assert generate.encode(data)==path.read_text()


if __name__ == '__main__':
    verify()
