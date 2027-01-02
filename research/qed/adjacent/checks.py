"""Independent bare inputs and mutations. The graph reducer runs at n=3 only."""
import ast
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
import unittest
from unittest.mock import patch

import adjacent as impl
import direct


ROOT = Path(__file__).resolve().parents[1]
# Reported by the series worker for the direct integrated moment route.
SIX = "87740416/1365 474004908032/1576575 134941783984192/260134875 131072"


def series():
    # Read the saved values without importing the moment pipeline.
    module = ast.parse((ROOT / "series/predictions.py").read_text())
    saved, = [ast.literal_eval(node.value) for node in module.body
              if isinstance(node, ast.Assign) and node.targets[0].id == "BLIND"]
    return {n: tuple(map(Q, row["A"].split())) for n, row in saved.items()}


def momentum(n):
    path = ROOT / "masters" / f"z{n}.first.json"
    values = json.loads(path.read_text())["AABB"]["overGammaCubed"]
    return tuple(map(Q, (values["-2"]["1"], values["-1"]["1"],
                         values["0"]["1"], values["0"]["zeta3"])))


class Checks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = impl.batch(6)

    def test_inputs(self):
        for n in (2,3):
            self.assertEqual(self.rows[n],momentum(n))
        saved = series()
        for n in range(2,6):
            self.assertEqual(self.rows[n],saved[n])
        self.assertEqual(self.rows[6],tuple(map(Q,SIX.split())))
        for n,row in self.rows.items():
            self.assertEqual(row[3],32*4**n)

    def test_position_space(self):
        table,row = direct.stored(),direct.direct(3)
        direct.compare(3,row,table)
        for i in range(4):
            wrong = row[:i]+(row[i]+1,)+row[i+1:]
            with self.assertRaises(ArithmeticError):
                direct.compare(3,wrong,table)
        with self.assertRaises(ArithmeticError):
            direct.compare(4,row,table)

    def test_low_order(self):
        # I[1,0] = L/x, I[2,0] = 1/(1+x).
        first,second = impl.integrals(2)
        self.assertEqual(first[0],{(-1,1):1,(0,1):-1})
        self.assertEqual(second[0],{(0,0):1,(1,0):-1})
        self.assertEqual(impl.batch(2),{2: self.rows[2]})

    def test_wrong_tail(self):
        with patch.object(impl,"regulator",return_value=(0,(0,0,0))):
            with self.assertRaisesRegex(ArithmeticError,"UV tail"):
                impl.batch(2)

    def test_mutated_period(self):
        moment = impl.moment
        def wrong(m,j,h,h2):
            a,c,t = moment(m,j,h,h2)
            return a,c,-t
        with patch.object(impl,"moment",side_effect=wrong):
            with self.assertRaisesRegex(ArithmeticError,"periods"):
                impl.batch(2)

    def test_lambda_table(self):
        # Direct Taylor series in x under the integral, with no IBP.
        # The producer's boundary routine returns only odd orders.
        H = [Q(0)]
        for i in range(1,32):
            H.append(H[-1]+Q(1,i))
        for k,row in enumerate(impl.integrals(10),1):
            for i,entry in enumerate(row):
                powers = list(impl.boundary(entry,11,H))
                direct = [-Q(comb(k+p-1,p),i+p+1) for p in range(1,12,2)]
                self.assertEqual(powers,direct)

    def test_beta_shift(self):
        # Check the residue and constant through every integer shift.
        H,H2 = [Q(0)],[Q(0)]
        for i in range(1,32):
            H.append(H[-1]+Q(1,i))
            H2.append(H2[-1]+Q(1,i*i))
        for z2,z3 in ((0,0),(1,0),(0,1)):
            def value(m):
                terms = [impl.moment(m,j,H,H2) for j in (0,1,2)]
                return [(a+b*z2+c*z3)/Q(t)
                        for (a,b,c),t in zip(terms,(1,1,2))]
            residue = [Q(1),Q(0),Q(0)]
            last = [Q(0),Q(z2),Q(z3)]
            self.assertEqual(value(-1),last)
            for q in range(21):
                prev = residue
                residue = [(q*r+s)/(q+1) for r,s in zip(prev,[0]+prev)]
                last = [(q*c+s+d-r)/(q+1)
                        for c,s,d,r in zip(last,[0]+last,residue,prev)]
                self.assertEqual(value(-q-2),last)
                pos,next_row = value(q),value(q+1)
                self.assertEqual([(q+1)*v for v in pos],
                                 [(q+2)*v-u for v,u in zip(next_row,[0]+next_row)])

    def test_finite_input_matters(self):
        # A wrong O(epsilon) two-loop term passes *both* pole checks.
        one = Q(1,240),Q(1,240),Q(0)
        two = Q(-1,80),Q(-3,320),Q(671,25920)+1
        bad = impl.batch(2,{2:(one,two)})[2]
        self.assertEqual([x-y for x,y in zip(bad,momentum(2))],
                         [0,0,-224*16,0])

    def test_bad_boundary(self):
        with self.assertRaises(ArithmeticError):
            list(impl.boundary({(-1,0):1},1,[Q(0)]))
        with self.assertRaises(ArithmeticError):
            impl.divide({(1,2):1})
        for n in (1,2.0,True):
            with self.assertRaises(ValueError):
                impl.batch(n)


if __name__ == "__main__":
    unittest.main()
