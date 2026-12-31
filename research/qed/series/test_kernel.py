"""Cross-check with an independently assembled Gaussian and spin trace."""
from fractions import Fraction as Q
from hashlib import sha256

from cartesian import oracle
from kernel import basis, evaluate, jet, cleared, divide, short_u


def run():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    golden = {"A": "39ad813fd1341cc1945fac828d16d5b534bfb01856a9917239cece1555c85ea9",
              "X": "dfe2b065f2559bba66afb83239b97b7e85b035aac648808ecce0061833ae33c3"}
    unit = {"A": -Q(18233,43740), "X": -Q(5141,9216), "two": -Q(2096,3645)}
    for name in unit:
        r = 1 if name == "two" else 2
        times = tuple(range(1, 3*r+1))
        assert short_u(name, times) == cleared(name, times)
        rows = basis(name, times, 50)
        for extra in range(2*r+1):
            direct = oracle(name, times, 4+extra)
            assert direct[1::2] == (0,0)
            assert list(direct[::2]) == evaluate(rows, extra)[:3]
        assert jet(cleared(name, times), 0)[0] == 2**(2*r)*{"A":477,"X":601,"two":11}[name]
        equal = (1,)*(3*r)
        assert evaluate(basis(name, equal, 2))[2] == unit[name] == oracle(name, equal, 4)[4]
        if r == 2:
            text = ";".join(f"{i},{j}="+",".join(map(str,row))
                            for (i,j), row in sorted(rows.items()))
            assert sha256(text.encode()).hexdigest() == golden[name]
            assert evaluate(basis(name, times, 2, phase=0))[2] != evaluate(rows)[2]
            # Homogeneity includes each Wick covariance's inverse-time weight.
            scaled = basis(name, tuple(Q(t, 2) for t in times), 2)
            for key, row in scaled.items():
                assert row == [rows[key][n]*2**(6+key[1]-2*n) for n in range(3)]
        print(name, "Cartesian agreement to b^4 at d=4…"+str(4+2*r),
              "and unit times at d=4. Exact jets through b^100.")
    for bad in (lambda: basis("A", (1,)*5, 1), lambda: basis("X",(1,)*5+(0,),1),
                lambda: jet({(-1, 0): 1}, 2), lambda: divide([1], [0])):
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")


if __name__ == "__main__":
    run()
