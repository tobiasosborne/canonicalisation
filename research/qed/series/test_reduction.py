"""Replay both bubble reductions and raw vs quotient numerator routes."""
from collections import defaultdict
from fractions import Fraction as Q

from kernel import evaluate, basis, cleared, jet
from moments import expand, evaluate_moments
from mixed import reduce_mixed
from predictions import BLIND, calculate
from rational import F, ONE, ZERO
from export import arrays
from reduce import Table, assemble, canonical_b, finish_b


def test_bubbles():
    for H in (2,4,6):
        for a,b,c,d,e in [(1,1,1,1,1),(2,1,1,1,1),(2,1,2,1,1),
                          (2,2,1,1,1),(3,1,1,1,1),(3,2,2,3,2),(4,5,1,3,4)]:
            routes = []
            for fn in (finish_b, reduce_mixed):
                t = Table()
                t.push(a+b+c+d,(canonical_b(((a,b),(c,d))),e,0),ONE)
                result = defaultdict(lambda:ZERO)
                fn(H,t,result)
                routes.append(result)
            for tag in ("1","B","spurious"):
                assert not (routes[0][tag]+routes[1][tag].times(-1))
            for tag,(p,q) in arrays(routes[1]).items():
                assert next(x for x in q if x) > 0
                num = ZERO if p == [0] else F(p)
                assert not (num+F(q)*routes[1][tag].times(-1))


def test_polynomial():
    for name in ("X","A"):
        point = (1,2,3,4,5,6)
        reference = basis(name,point,2)
        U0 = jet(cleared(name,point),0)[0]/16
        data = expand(name,2)
        folded = expand(name,2,integrated=True)
        for extra in range(5):
            assert evaluate_moments(data,point,U0,extra) == evaluate(reference,extra)[2]
        for j in range(5):
            a = dict(assemble(name,data,j))
            b = dict(assemble(name,folded,j))
            assert a.keys() == b.keys()
            assert all(not (a[k]+b[k].times(-1)) for k in a)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    test_bubbles()
    print("Both bubble reductions agree as rational functions at 21 index tuples.")
    test_polynomial()
    print("Folded and raw Schwinger numerators agree at four photons.")
    for name, row in calculate(2).items():
        assert row == tuple(map(Q, BLIND[2][name].split()))
    print("Integrated four-photon results agree with the blind values.")
