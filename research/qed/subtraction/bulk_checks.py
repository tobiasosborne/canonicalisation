"""Independent identities and complete finite replay at the selected orders."""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
import csv
import sys
import unittest
from unittest.mock import patch

import bulk
import periods


def references():
    lines = (Path(__file__).resolve().parents[1]/"exchange"/"bare.txt").read_text()
    out = {}
    for i,line in enumerate(lines.splitlines(),2):
        n,a,b,c,d = line.split()
        if int(n)!=i:
            raise ArithmeticError("out-of-order exchange data")
        out[i] = tuple(map(Q,(a,b,c,d)))
    return out


def logistic():
    """The same arc constant from the logistic moments in crossed/bulk."""
    path = Path(__file__).resolve().parents[1]/"crossed/bulk/coefficients.csv"
    with path.open() as f:
        return {int(r["n"]):tuple(Q(r[k]) for k in ("rational","zeta2","zeta3"))
                for r in csv.DictReader(f)}


class Replay(unittest.TestCase):
    def test_exact(self):
        lower = bulk.lower(LIMIT)
        expected = references()
        arc = logistic()
        for n in range(2,LIMIT+1):
            value = bulk.finite(n)
            self.assertEqual(tuple(value),arc[n])
            u,v,_ = lower[n]
            self.assertEqual(bulk.restore(n,value,u,v),expected[n])
            r,z,s = value
            with self.assertRaisesRegex(ArithmeticError,"conversion"):
                bulk.restore(n,(r,z+1,s),u,v)
            # Changing just the rational part will leave the zeta2 check green.
            self.assertNotEqual(bulk.restore(n,(r+1,z,s),u,v),expected[n])
            if n==2:
                self.assertEqual(value,(Q(531193,540),Q(416,15),Q(-38257,40)))

    def test_photons(self):
        # Compare with two independent beta integrals and the binomial
        # coefficient before the partial fraction and parity steps.
        for q in range(5):
            for u in range(q+1):
                for v in range(q+1):
                    for i in range(2*q+4):
                        row = bulk.partial(q,u,v,i)
                        for l in (0,1,2,7):
                            def beta(k):
                                return Q(factorial(k)*factorial(l+q-k),factorial(l+q+1))
                            value = comb(l+q+1,l)*beta(u)*beta(v)/(2*l+i+1)
                            self.assertEqual(value,sum(c*(Q(2*l+s)**-k if s else (2*l)**k)
                                                       for (s,k),c in row.items()))

    def test_linear_factors(self):
        x = Q(3,10)
        def letter(s):
            return 1-s*x if s else x
        for p in range(-10,16):
            for h in range(10):
                self.assertEqual(x**p/(1-x*x)**h,
                    sum(c*letter(r)**q for (r,q),c in periods.decompose(p,h).items()))
            for s in (-1,0,1):
                for t in (-1,0,1):
                    self.assertEqual(letter(s)**p/letter(t),
                        sum(c*letter(r)**q for (r,q),c in periods.divide(s,p,t).items()))

    def test_endpoints(self):
        # Arc Y¹/(1+Y)(1+R Y) has integral -log(R)/(1-R).
        self.assertEqual(bulk.arc(1,1,1),{(0,1,1):-1})
        self.assertEqual(bulk.edge(0,2),(2,-1,Q(1,2)))
        self.assertEqual(bulk.edge(1,1),(-2,1,0))
        # ∫ x log(x) = -1/4 detects the upper boundary term.
        row = {(1,0,1,0,0):Q(1)}
        self.assertEqual(periods.evaluate(row),(Q(-1,4),0,0))
        with patch.object(periods,"boundary",return_value=(0,0)):
            self.assertNotEqual(periods.evaluate(row),(Q(-1,4),0,0))
        with self.assertRaisesRegex(ArithmeticError,"polylogarithm"):
            periods.evaluate({(1,0,0,2,1):1})
        with self.assertRaisesRegex(ArithmeticError,"single logarithm"):
            periods.evaluate({(-1,0,0,1,1):1})
        with self.assertRaisesRegex(ArithmeticError,"mixed logarithms"):
            periods.evaluate({(0,1,1,1,1):1})
        with self.assertRaisesRegex(ArithmeticError,"wedge"):
            bulk.collapse({(0,0,0,1,1):{(1,0,0):1}})
        for n in (False,1,2.0):
            with self.assertRaises(ValueError):
                bulk.finite(n)


if __name__=="__main__":
    LIMIT = 2
    for option,n in (("--full",4),("--extended",5)):
        if option in sys.argv:
            LIMIT = n
            sys.argv.remove(option)
    unittest.main()
