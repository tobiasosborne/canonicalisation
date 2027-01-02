"""Adversarial and algebraically independent low-order checks."""
from dataclasses import replace
from math import comb, factorial
from unittest import TestCase, main

from ratios import (DEPTH, Q, UNIT, atan, coefficients, combine, constants, digits,
                    limits, narrow, ratios, weights, zeta)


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

    def test_differences(self):
        for n, k in ((3,1), (20,5), (50,DEPTH)):
            w = weights(n,k)
            self.assertEqual([sum(v/Q(m)**j for m,v in w.items()) for j in range(k+1)],
                             [1]+[0]*k)
            # The first power left behind has a definite size.
            self.assertNotEqual(sum(v/Q(m)**(k+1) for m,v in w.items()), 0)
        table = {m: (Q(-m),Q(1-m),Q(-m),Q(1-m)) for m in range(9,13)}
        low, high = combine(table,0,12,3)
        self.assertEqual(high-low, sum(map(abs,weights(12,3).values())))

    def test_limit(self):
        """Evidence at finite order, and errors that would spoil it."""
        data, c = coefficients(), constants()
        table = {n: ratios(row,c) for n,row in data.items()}
        def worst(changed):
            *_, (_,_,_,low,high) = limits(changed,c)
            return max(abs(low),abs(high))
        rows = list(limits(table,c))
        for two0,two1,three0,three1 in (row[1:] for row in rows[-1:]):
            self.assertTrue(0 < two0 <= two1 < Q(1,10**10))
            self.assertTrue(0 < three0 <= three1 < Q(1,10**10))
        # Each further power removed brings both ratios closer.
        for a,b in zip(rows,rows[1:]):
            for j in (1,3):
                self.assertLess(4*max(map(abs,b[j:j+2])), min(map(abs,a[j:j+2])))
        # A finite shift of the second mass coefficient grows with n.
        shift = lambda n,d: (4-4*n)*d/(c[0]*c[0])
        bad = {n: (*v[:2], v[2]+shift(n,Q(1,10**9)), v[3]+shift(n,Q(1,10**9)))
               for n,v in table.items()}
        self.assertGreater(worst(bad), Q(1,10**8))
        # So does a relative error 10^-12 in one crossed integral or in R0.
        for key in ("x_rational","offset"):
            row = replace(data[46], **{key: getattr(data[46],key)*(1+Q(1,10**12))})
            self.assertGreater(worst({**table, 46: ratios(row,c)}), Q(1,10**4))

    def test_pauli(self):
        """[t^2n] of t^2 cosh((2+a)t)/sinh^2 t, at second order in a."""
        last = 51
        sinh2 = [Q(2**(2*i+1),factorial(2*i+2)) for i in range(last)]
        inverse = [Q(1)]
        for i in range(1,last):
            inverse.append(-sum(sinh2[j]*inverse[i-j] for j in range(1,i+1)))
        cosh = [Q(4**i,factorial(2*i)) for i in range(last)]
        plain = [sum(cosh[j]*inverse[i-j] for j in range(i+1)) for i in range(last)]
        rows = coefficients()
        base = plain[2]/rows[2].one
        for n,row in rows.items():
            # The chirality with a field gives the spinor loop beyond n=1.
            # In these units z^n is 4^n t^(2n).
            self.assertEqual(plain[n]*factorial(2*n-3)/4**(n-2), base*row.one)
        # One more power of t^2/2 per pair of spin insertions. The Gamma function
        # from the mass is the same at fixed n.
        ratio = {n: plain[n-1]/plain[n]/2 for n in range(2,last)}
        value = sum(w*ratio[n] for n,w in weights(50,DEPTH).items())
        a,b = constants()[:2]
        self.assertTrue(-b/2-Q(1,10**10) < value < -a/2+Q(1,10**10))


if __name__ == "__main__":
    main()
