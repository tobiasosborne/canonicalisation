"""Independent bare inputs and mutations. No graph reducer runs here."""
import ast
from fractions import Fraction as Q
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import adjacent as impl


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
