"""Checks via Cartesian IBPs generated independently of the triangular rules."""
from fractions import Fraction
from itertools import product
from math import factorial, comb
from evaluate import laurent, evaluate
import replay
from random import Random

from reduce import Z, T, M, N, integral, reduce_terms, solve, images
from rational import d, Rat

LINES = ((1,0,0), (1,1,0), (1,0,1), (1,1,1), (0,1,0), (0,0,1))
# 2 G_ij in (A,B,C,H,U,V,1)
GRAM = {
    (0,0): (2,0,0,0,0,0,-2), (0,1): (-1,1,0,0,-1,0,0),
    (0,2): (-1,0,1,0,0,-1,0), (1,1): (0,0,0,0,2,0,0),
    (1,2): (1,-1,-1,1,0,0,0), (2,2): (0,0,0,0,0,2,0)
}


def row(n, i, j):
    """div_{k_i}(k_j times integrand), full signed-index expansion."""
    terms = {n: d if i == j else Rat(0)}
    for l, vec in enumerate(LINES):
        for k, x in enumerate(vec):
            for m, g in enumerate(GRAM[min(k,j), max(k,j)]):
                factor = -n[l]*vec[i]*x*g
                if factor:
                    target = tuple(a + (t == l) - (t == m) for t, a in enumerate(n))
                    terms[target] = terms.get(target, Rat(0)) + factor
    return {k: v for k, v in terms.items() if v}


def check_ibp(seeds):
    for n in seeds:
        for i,j in product(range(3), repeat=2):
            residual = Z
            for key, weight in row(n,i,j).items():
                residual += integral(*key)*weight
            assert residual == Z, (n, i,j, residual)


def at(x, point):
    def poly(p):
        return sum(a*point**i for i,a in enumerate(p))
    return Fraction(poly(x.num), poly(x.den))


def fourier_1d(powers):
    """I/T at d=1 for four unpinched massive lines via real-space convolution."""
    p = [Fraction(1)]
    for n in powers:
        # Fourier transform is pi exp(-|x|) times this polynomial.
        q = [Fraction(comb(2*n-k-2,n-1), 2**(2*n-2-k)*factorial(k)) for k in range(n)]
        r = [Fraction(0)]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q):
                r[i+j] += a*b
        p = r
    return sum(a*factorial(i)/4**(i+1) for i,a in enumerate(p))


def check_fourier():
    for powers in [(1,1,1,1), (2,1,1,1), (2,3,1,2), (3,1,3,1), (2,2,2,2)]:
        t,m,n = integral(*powers,0,0)
        assert not m
        assert at(t,1) + at(n,1)/4 == fourier_1d(powers)


def check_masters():
    q = Fraction
    assert integral(1,1,1,0,0,0) == T
    assert integral(0,1,1,0,1,1) == M
    assert integral(1,1,1,1,0,0) == N
    assert integral(1,0,1,0,1,1) == Z
    assert integral(1,0,0,1,0,1) == Z
    assert integral(1,1,1,-1,0,0) == T*(-2)
    assert integral(1,1,1,0,1,1) == (T*((d-2)*(d-2)/(4*(d-3)*(d-3)))
                                      + M*((3*d-8)/(4*(d-3))))
    assert integral(2,1,1,1,0,0) == N*((8-3*d)/8)
    # Closed IBP result. The printed M coefficient in hep-ph/0503209
    # (6.26) instead gives an unphysical fourth-order pole, tested below.
    j = integral(1,1,1,1,1,1)
    f = (3*d-10)*(3*d-8)
    assert j == (N*(f/(16*(d-4)*(d-4))) + M*(f/(4*(2*d-7)*(d-4)))
                 + T*((d-2)*(d-2)*(5*d-18)/(8*(d-4)*(d-4)*(d-3))))
    assert laurent(j) == {-1: {'zeta3': 2},
                          0: {'zeta3': 6, 'pi^4': q(-11,45), 'L^4': q(4,3),
                              'pi^2*L^2': q(-4,3), 'a4': 32}}
    wrong = j - M*j[1] + M*(4*(d-4)/(2*d-7))
    assert laurent(wrong)[-4] == {'1': q(1,3)}
    # Multiplication by e^-3 tests all 7 stored orders of M/T and N/T.
    for n in [(0,1,1,0,1,1),(1,1,1,1,0,0)]:
        terms = [dict(powers=list(n),num=[8],den=[64,-48,12,-1])]
        computed = evaluate(terms)
        assert replay.alternate(replay.add_claim(terms)) == {
            str(k): v for k,v in computed['overGammaCubed'].items()}
    assert laurent(integral(1,1,1,0,1,1))[0] == {'zeta3': q(8,3), '1': q(-139,3)}


def check_corruptions():
    # Preserve the input across replay. Wrong orbit pullback with a fixed
    # numerator looks plausible but changes a nonzero coefficient.
    original = (2,1,1,-1,1,1)
    good = integral(*original)
    for n in images(original):
        assert integral(*n) == good
    bad = (1,2,1,-1,1,1)
    assert good != integral(*bad)
    term = dict(powers=list(original), num=[-4,1], den=[1,1])
    other = dict(term, powers=[1,2,-1,1,1,1])
    target = reduce_terms([term, other])
    assert target == good*(2*(d-4)/(1+d))
    assert target != reduce_terms([term])
    assert target != reduce_terms([term, dict(other, num=[-3,1])])
    assert target != reduce_terms([term, dict(other, powers=list(bad))])
    sample = evaluate({'AABB': [term], 'ABAB': [term,other]})
    assert sample['ABAB']['masters'] == target.json()
    assert sample['AABB']['masters'] != target.json()
    for broken in [dict(term, den=[0,0]), dict(term, num=[]), dict(term, den=[True]),
                   dict(term, powers=[1]*5), dict(term, multiplicity=2),
                   dict(term, powers=[1]*6, num=[1], den=[16,-8,1])]:
        try:
            evaluate([broken])
        except (ValueError, ZeroDivisionError):
            continue
        raise AssertionError(broken)


def check_replay():
    terms = [dict(powers=list(n), num=[2,-1], den=[1,1]) for n in
             [(2,1,1,-1,1,1), (1,1,1,1,1,1), (-1,2,1,-1,2,1), (2,1,1,2,0,1)]]
    import json
    claim = json.loads(json.dumps(evaluate(terms)))
    assert replay.verify(terms, claim) == claim['overGammaCubed']
    for i in range(3):
        changed = json.loads(json.dumps(evaluate(terms)))
        if i == 0:
            changed['terms'] -= 1
        if i == 1:
            changed['masters']['T']['num'][0] += 1
        if i == 2:
            changed['overGammaCubed']['0']['1'] = '12'
        try:
            replay.verify(terms, changed)
        except ValueError:
            continue
        raise AssertionError('accepted corrupted replay')


def check_field():
    rng = Random(541)
    point = Fraction(29,13)
    for a,b in [(1,-4),(2,-9),(3,-8),(4,5),(5,1237),(1,0)]:
        f = Rat([b,a])
        p = f*f*f
        x = Rat([1,1,1])
        assert (p*x)/(f*f*x) == f
        assert (x/f)*p == x*f*f
        assert (p/-18)*(-6) == p/3
    for _ in range(120):
        def draw():
            return Rat([rng.randrange(-9,10) for _ in range(5)] + [1])
        a,b,c = draw(),draw(),draw()
        x,y = (a*b)/(b*c), (a*c)/(a*b)
        assert x == a/c and y == c/b
        assert at(x+y,point) == at(a,point)/at(c,point) + at(c,point)/at(b,point)
        assert x*y == a/b


if __name__ == '__main__':
    check_field()
    check_replay()
    check_fourier()
    check_masters()
    check_corruptions()
    seeds = [(1,1,1,1,1,1), (2,1,1,2,1,1), (1,1,1,0,1,1),
             (1,1,1,-1,1,1), (0,1,2,-1,1,2), (1,2,1,-2,0,1),
             (2,1,1,0,3,-2), (2,1,1,1,-1,2), (2,1,1,1,1,0),
             (-1,1,2,-1,1,2), (3,1,1,-1,2,1), (1,1,1,1,-1,-1)]
    check_ibp(seeds)
    print(f"Passed {len(seeds)*9} Cartesian IBPs, 5 Fourier values, masters, field and corruptions")
    print(solve.cache_info())
