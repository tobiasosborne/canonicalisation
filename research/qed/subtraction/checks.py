"""Check the UV projection against exact lower-loop and saved independent data."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
import sys
import unittest

from subtraction import ROOT, lower, regulator
from arcs import projection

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


def trace(routes):
    """Polynomial interpolation at five dimensions, degree at most four."""
    for d in range(4,9):
        m = d-2
        expected, actual = {}, {}
        for internal, external in [((0,1),(2,3)), ((1,2),(0,3)), ((0,2),(1,3))]:
            crossed = internal == (0,2)
            v = m*(d*d-10*d+8) if crossed else -m**3
            both = tuple(sorted((internal, external)))
            expected[both,1,False] = 4*v
            for f in (0,2):
                expected[(internal,),f,False] = -d*(d*d-6*d+4) if crossed else d*m*m
                expected[both,f,True] = Q((d-4)*v,2)
        for (blocks, pairs), freq in routes.items():
            wick = tuple((i,j) for i,j,_ in pairs)
            if not wick or (len(wick)==1 and wick[0][1]==3):
                continue
            count = prod(d-4-j for j in range(blocks))
            spectator = any(j==3 and q==0 for i,j,q in pairs)
            for spin, w in freq.items():
                key = wick, abs(spin[-1]), spectator
                actual[key] = actual.get(key, 0)+Q(w*count, 2**len(pairs))
        if actual != expected:
            raise ArithmeticError(f"incomplete or incorrect long trace at d={d}")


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

    def test_arcs(self):
        target = {
            2: ("544/15", "531193/540", "416/15"),
            3: ("-2112/35", "29487467/5400", "-3328/63"),
            4: ("5312/21", "3446554577243/203212800", "3328/15"),
            5: ("-186880/99", "137184499120591/1341204480", "-53248/33"),
        }
        lines = (ROOT / "exchange" / "bare.txt").read_text().splitlines()
        for n,(one,two,_) in lower(5).items():
            dp,sp,r,z = projection(n,one,two)
            expected = lines[n-2].split()
            self.assertEqual(dp, Q(expected[1]))
            self.assertEqual((sp,Q(expected[3])-r,-z),tuple(map(Q,target[n])))
            wrong = projection(n,one,(*two[:2],0))
            self.assertEqual(wrong[:2], (dp,sp))
            self.assertNotEqual(wrong[2],r)
            with self.assertRaisesRegex(ArithmeticError,"jet"):
                projection(n,(*one[:2],one[2]+1),two)

    def test_trace(self):
        routes = spin_routes("X")
        trace(routes)
        # Keep zero-valued keys at d=4. Missing spectator routes or an
        # entire matching must fail even before fitting the dimension jet.
        physical = {k:v for k,v in routes.items() if not any(
            j==3 and q==0 for i,j,q in k[1]) or len(k[1])!=2}
        self.assertEqual(len(routes)-len(physical), 30)
        with self.assertRaisesRegex(ArithmeticError, "trace"):
            trace(physical)
        no_cross = {k:v for k,v in routes.items()
                    if tuple((i,j) for i,j,_ in k[1]) != ((0,2),(1,3))}
        with self.assertRaisesRegex(ArithmeticError, "trace"):
            trace(no_cross)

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
