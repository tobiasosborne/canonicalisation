"""Exact checks for the weak-field vacuum family. Run with python3 -B."""

from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import argparse
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations
from fractions import Fraction as Q
import json
from math import comb, factorial, prod
from pathlib import Path
from unittest.mock import patch

import angular
import cycles
import generate
import integrand
import oracle
import rotations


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


def two_loop(n, frozen=False, rank=4):
    terms = generate.generate(n,('AA',),rank=rank)['AA']
    bare = defaultdict(int)
    for t in terms:
        for i,v in sunset(t,frozen).items():
            bare[i] -= v/16
    assert all(not v for i,v in bare.items() if i < -1)
    # One factor x coth x per plane at b^(2n), for the one-loop insertion.
    spin = {4:{2:Q(1,15),3:-Q(2,189),4:Q(1,675)},2:{2:-Q(1,45)}}[rank][n]
    degree = 2*n-3
    scale = spin*factorial(degree)
    harmonic = sum(Q(1,j) for j in range(1,degree+1))
    pole = -Q(3,4)*(4-4*n)*scale
    finite = pole*(harmonic+Q(4,3)) + Q(3,2)*scale
    return (bare[-1],bare[0]), (bare[-1]+pole,bare[0]+finite)


def labelled(count):
    """Pin external label zero. Quotient two identical endpoint pairs directly."""
    slots = range(1,count+4)
    words = set()
    for a,b,c,d in combinations(slots,4):
        for external in permutations(range(1,count)):
            for partner in (b,c,d):
                labels = iter(external)
                word = tuple(-1 if i in (a,partner) else
                             -2 if i in (b,c,d) else next(labels) for i in slots)
                words.add(word)
    classes = Counter(tuple(i for i in w if i<0) for w in words)
    return (classes[-1,-1,-2,-2]+classes[-1,-2,-2,-1],classes[-1,-2,-1,-2])


def verify_moments():
    # The first route uses a full Gram matrix, the second two partial contractions.
    for n in (2,4,6):
        den,terms = angular.orbit(n)
        other,weights = cycles.system(n)
        assert den==other
        for mate,poly in terms:
            shape,sign = angular.classify(mate)
            assert poly==angular.scale(weights[shape],sign)

    # A third route solves the rotational stationarity equations for P and
    # then polarises the self-dual sphere. The Gram matrix has rank three.
    gram = {(0,0):5,(0,1):-1,(0,2):2,(1,1):7,(1,2):3,(2,2):8}
    edges = tuple((a,b,h) for a,b in gram for h in (1,2) if h==2 or a!=b)
    for d in (7,9):
        rotation = rotations.Rotations(d,gram)
        count = 0
        for n in (2,4,6,8):
            den = oracle.polynomial(cycles.denominator(n),d)
            for k in range(n//2,n+1):
                for key in combinations_with_replacement(edges,k):
                    if sum(h for _,_,h in key)!=n:
                        continue
                    count += 1
                    expansion = cycles.average(key,n)
                    actual = Q(sum(oracle.polynomial(p,d)*prod(gram[e] for e in dots)
                                   for dots,p in expansion.items()),den)
                    assert actual==rotation.evaluate(key), (key,d)
                    if n<=4:
                        assert expansion==angular.average(key,n)
        assert count==1374
        print(f'd={d}: {count} mixed J and P moments match the rotation equations',flush=True)


def checksums(n):
    return {2:'de3bb97c42503c5b3fa5899499f5c9fe92a99ebe04c578bd295ccc81a35c20a0',
            3:'632c2f62d552a4e871afb5598b8a7e1f448f563fe21e05437e2e455c46758fb1',
            4:'082086324d46e307326d8178b3a220812cc0fb861112cffe196c86e6593cc19e'}[n]


def verify_data(n, replay):
    path = Path(__file__).with_name(f'z{n}.json')
    payload = path.read_bytes()
    assert sha256(payload).hexdigest()==checksums(n)
    data = json.loads(payload)
    assert tuple(data)==('AABB','ABAB')
    assert generate.encode(data).encode()==payload
    for label,terms in data.items():
        assert not any(t['powers'][3]>0 for t in terms if label=='AABB')
        if not replay:
            continue
        table = integrand.dressed(label,2*n)
        assert terms == list(generate.project(table,label,2*n))
        _,ds = oracle.momenta(label,4)
        total = oracle.evaluate(terms,4,ds)*ds[4]*ds[5]
        assert total == oracle.angular4(label,2*n)
        # One corrupted rational function must be visible to the numeric probe.
        first = terms[0]
        mutation = dict(first,num=[first['num'][0]+1]+first['num'][1:])
        assert oracle.evaluate([first],4,ds) != oracle.evaluate([mutation],4,ds)
        # Exact second sample with spectator momenta and photon indices.
        ks,_ = oracle.momenta(label,6)
        J = oracle.structure(1,0,0)
        checked = oracle.inverse_trace(label,ks,J,2*n)
        assert checked == oracle.unaveraged(table,ks,J)
        if n==2:
            no_phase = integrand.dressed(label,4,pairs=())
            assert checked != oracle.unaveraged(no_phase,ks,J)
        print(f'{label} b^{2*n}: {len(table)} trace terms, {len(terms)} integrals; '
              f'd=4 {total}, d=6 {checked}', flush=True)
        del table
    if not replay:
        mode = '--extended' if n==4 else '--full'
        print(f'z{n}.json digest and encoding OK. Use {mode} for regeneration.')


PLANE_J = ((0,1,0,0),(-1,0,0,0),(0,0,0,0),(0,0,0,0))


def sampled(label, trace_rank=2, loop_rank=2, moment_rank=2):
    """Order b^4 in one plane, at one point in d=6 and averaged in d=4.

    Three different numbers could be confused: tr 1 = 4 of the spinors, and
    the rank that enters closed J^2 loops and the moments of J.
    """
    original = integrand.trace
    def trace(word, rank=2):
        if not word:
            return {(0,()):trace_rank}
        return original(word,loop_rank)
    integrand.spin_trace.cache_clear()
    original.cache_clear()
    with patch.object(integrand,'trace',trace):
        table = integrand.dressed(label,4,rank=2)
    integrand.spin_trace.cache_clear()
    original.cache_clear()
    ks,_ = oracle.momenta(label,6)
    _,ds = oracle.momenta(label,4)
    terms = list(generate.project(table,label,4,rank=moment_rank))
    return (oracle.unaveraged(table,ks,PLANE_J),oracle.evaluate(terms,4,ds)*ds[4]*ds[5])


def plane_channel(label):
    """Compare with the direct inverse, then confuse one number at a time."""
    ks,_ = oracle.momenta(label,6)
    direct = oracle.inverse_trace(label,ks,PLANE_J,4), oracle.plane4(label)
    assert sampled(label,4)==direct
    half = sampled(label,trace_rank=2)
    assert half==tuple(x/2 for x in direct) and all(direct)
    loops = sampled(label,4,loop_rank=4)
    assert loops[0]!=direct[0] and loops[1]!=direct[1]
    moments = sampled(label,4,moment_rank=4)
    assert moments[0]==direct[0] and moments[1]!=direct[1]
    return direct


def verify_plane():
    """The magnetic field of rank two, which shares the code of rank four."""
    with ProcessPoolExecutor(2) as pool:
        for label,(six,four) in zip(('AABB','ABAB'),pool.map(plane_channel,('AABB','ABAB'))):
            print(f'{label} b^4 in one plane: d=4 {four}, d=6 {six}',flush=True)
    for n in (2,4,6):
        den,terms = angular.orbit(n,2)
        other,weights = cycles.system(n,2)
        for mate,poly in terms:
            shape,sign = angular.classify(mate)
            assert angular.times(poly,other)==angular.times(angular.scale(weights[shape],sign),den)
    # At b^2 one invariant survives, and it is proportional to the rank.
    one,two = (generate.generate(1,rank=r) for r in (2,4))
    for label,terms in one.items():
        value = lambda t,d: Q(oracle.polynomial(t['num'],d),oracle.polynomial(t['den'],d))
        assert [t['powers'] for t in terms]==[t['powers'] for t in two[label]]
        assert all(2*value(s,d)==value(t,d) for s,t in zip(terms,two[label]) for d in range(5,25))
    # Ritus: the coefficient 40/9 of X^2, derived in ../twoloop.
    bare,matched = two_loop(2,rank=2)
    assert matched==(0,-Q(1,45)*Q(40,9))
    print(f'two-loop b^4 in one plane: bare {bare}, after mass insertion {matched}',flush=True)
    for rank in (0,1,3,6,True,'2'):
        try:
            integrand.dressed('AABB',4,rank=rank)
        except ValueError:
            continue
        raise AssertionError('unsupported rank accepted')


def verify(full,extended):
    if not __debug__:
        raise RuntimeError('checks require Python assertions, unset PYTHONOPTIMIZE')
    verify_moments()
    direct = generate.route(integrand.dressed('AABB',2),'AABB')
    rotated = integrand.dressed('ABBA',2,((3,0),(1,2)))
    assert generate.route(rotated,'ABBA')==direct
    wrong = integrand.dressed('ABBA',2,((0,3),(1,2)))
    assert generate.route(wrong,'ABBA')!=direct
    assert labelled(4)==(420,210)
    assert labelled(6)==(30240,15120)
    for n,expected in ((2,Q(5,12)),(3,-Q(7,15)),(4,Q(2221,1575))):
        bare, matched = two_loop(n)
        print(f'two-loop b^{2*n}: bare {bare}, after mass insertion {matched}', flush=True)
        assert matched==(0,expected)
    assert two_loop(2,True)[1] == (0,Q(47,60))
    assert integrand.phase_step({(0,(0,0),((0,1,1),)):1},((0,1),)) == {
        (0,(0,0),()):4}
    verify_plane()
    for n,replay in ((2,True),(3,full),(4,extended)):
        verify_data(n,replay)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='also regenerate z3.json in memory')
    parser.add_argument('--extended',action='store_true',help='also regenerate z4.json in memory')
    args = parser.parse_args()
    verify(args.full,args.extended)
