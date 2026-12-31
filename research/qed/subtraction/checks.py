"""Check the UV projection against exact lower-loop and saved independent data."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
import sys
import unittest

from subtraction import ROOT, lower, regulator

sys.path.insert(0, str(ROOT / "series"))
from kernel import matching, minors, spin_routes
sys.path.pop(0)


def poles(rows, lower_data, adjacent, crossed):
    if set(rows) != set(range(2, 51)) or set(crossed) != set(range(2, 9)):
        raise ArithmeticError("incomplete coverage")
    for n, (double, simple, _) in rows.items():
        one, _, finite = lower_data[n]
        p = 4-4*n
        g = p*one[0]
        if (double, simple) != (4**n*24*g,
                                4**n*(64*finite+20*g-48*one[0]+24*p*one[1])):
            raise ArithmeticError(f"lower-loop mismatch at {n}")
        if n in crossed and (double, simple) != crossed[n]:
            raise ArithmeticError(f"direct crossed mismatch at {n}")
        d, s = adjacent[n]
        total = ((double+2*d)/(128*4**n), (simple+2*s)/(128*4**n))
        predicted = (9*p*g/32, 3*p*finite/4+(Q(3*p,4)-Q(141,64))*g+9*p*p*one[1]/32)
        if total != predicted:
            raise ArithmeticError(f"matching mismatch at {n}")


def saved(folder):
    lines = (ROOT / folder / "bare.txt").read_text().splitlines()
    out = {}
    for n, line in enumerate(lines, 2):
        j, a, b, _, _ = line.split()
        if int(j) != n:
            raise ArithmeticError("non-consecutive input")
        out[n] = Q(a), Q(b)
    return out


class Checks(unittest.TestCase):
    def test_poles(self):
        data = lower(50)
        rows = {n: regulator(n, *v[:2]) for n, v in data.items()}
        adjacent, crossed = saved("adjacent"), saved("exchange")
        poles(rows, data, adjacent, crossed)
        self.assertEqual(rows[2][:2], (Q(-32,5), Q(176,15)))
        with self.assertRaisesRegex(ArithmeticError, "incomplete"):
            poles({}, data, adjacent, crossed)
        a, b = adjacent[50]
        with self.assertRaisesRegex(ArithmeticError, "matching"):
            poles(rows, data, {**adjacent, 50: (a, b+1)}, crossed)
        u, v, _ = data[2]
        wrong = regulator(2, u, (*v[:2], 0))
        self.assertEqual(rows[2][2]-wrong[2], 4**3*16*v[2])
        self.assertEqual(wrong[:2], rows[2][:2])
        for bad in (1, 2.0, False):
            with self.assertRaises(ValueError):
                regulator(bad, u, v)
        with self.assertRaisesRegex(ArithmeticError, "pole"):
            regulator(2, u, (0, *v[1:]))

    def test_trace(self):
        # Polynomial interpolation at five dimensions, degree at most four.
        for d in range(4, 9):
            m = d-2
            weights = {}
            for (blocks, pairs), freq in spin_routes("X").items():
                wick = tuple((i,j) for i,j,_ in pairs)
                if not wick or (len(wick)==1 and wick[0][1]==3):
                    continue
                count = prod(d-4-j for j in range(blocks))
                for spin, w in freq.items():
                    key = wick, abs(spin[-1])
                    weights[key] = weights.get(key, 0)+Q(w*count, 2**len(pairs))
            for (wick, f), w in weights.items():
                crossed = (0,2) in wick
                if len(wick)==1:
                    expected = -d*(d*d-6*d+4) if crossed else d*m*m
                    self.assertIn(f, (0,2))
                else:
                    v = m*(d*d-10*d+8) if crossed else -m**3
                    expected = 4*v if f==1 else Q((d-4)*v,2)
                self.assertEqual(w, expected)

    def test_faces(self):
        faces = {(0,1,4),(1,2,5),(2,3,4),(0,3,5)}
        faces.update(tuple(j for j in range(6) if j!=i) for i in range(4))
        marginal = set()
        for r in range(1,7):
            for face in combinations(range(6), r):
                def degree(mark=None):
                    return min(len(set(face)-set(sel)-set(mark or ()))
                               for w,g,sel in minors("X",mark))
                for wick in matching(list(range(4))):
                    power = (r-(2+len(wick))*degree()+sum(map(degree,wick))
                             + 4*int(set(face)>=set(range(4))))
                    self.assertGreaterEqual(power,0)
                    if power==0:
                        marginal.add(face)
                        if r==3:
                            self.assertIn(face[:2], wick)
        self.assertEqual(marginal, faces)


if __name__ == "__main__":
    unittest.main()
