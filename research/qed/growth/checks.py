"""Adversarial and algebraically independent low-order checks."""
from dataclasses import replace
from math import comb
from unittest import TestCase, main

from ratios import Q, UNIT, atan, coefficients, constants, digits, narrow, ratios, zeta


class Growth(TestCase):
    def test_cube_moments(self):
        # Integrate the expanded polynomial (1-xyz)^i term by term.
        total = Q()
        for i in range(18):
            beta = sum(Q((-1)**j*comb(i,j),(j+1)**3) for j in range(i+1))
            self.assertTrue(0 < beta <= 1)
            total += beta/2**(i+1)
            lo,hi = zeta(i+1)
            self.assertEqual(lo,4*total/3)
            self.assertEqual(hi-lo,Q(4,3*2**(i+1)))

    def test_rounding(self):
        self.assertEqual(narrow(Q(-1,3),Q(1,3),1), (Q(-2,5),Q(2,5)))
        self.assertEqual(narrow(Q(1),Q(1),8), (1,1))
        self.assertEqual(digits(Q(1,UNIT)), "0."+"0"*23+"1")
        with self.assertRaises(ValueError):
            digits(Q(1,3))
        for d in (5,239):
            for m in range(1,6):
                a,b = atan(d,m)
                c,e = atan(d,m+1)
                self.assertTrue(a <= c < e <= b)

    def test_bounds_and_failures(self):
        data = coefficients()
        c = constants()
        for row in data.values():
            if row.x_rational is None:
                with self.assertRaises(ValueError):
                    ratios(row,c)
                continue
            l2,h2,l3,h3 = ratios(row,c)
            # All corners, evaluating the original signed expression
            # before division by U0 instead of the normalized one.
            for P in c[:2]:
                v2 = row.two/(row.one*P)
                self.assertTrue(l2 <= v2 <= h2)
                for L in c[4:]:
                    for Z in c[2:4]:
                        d = row.finite()['1'] + row.zeta*Z + row.pi2*P + row.pi2_log2*P*L
                        self.assertTrue(l3 <= d/(row.one*P*P) <= h3)
        bad = replace(data[3], pi2_log2=-data[3].pi2_log2)
        with self.assertRaises(ArithmeticError):
            ratios(bad,c)
        with self.assertRaises(ArithmeticError):
            ratios(data[2], (*c[:2],Q(1),Q(2),*c[4:]))


if __name__ == "__main__":
    main()
