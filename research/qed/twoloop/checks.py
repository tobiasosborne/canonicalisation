"""Cross-checks kept separate from the producer. Run via check.sh."""
from fractions import Fraction as F
from math import comb, factorial
from unittest import TestCase, main

from diagonal import batch
from oracle import raw
from powers import bare_series
from sunset import E, W, bare, insertion, integrate, one, self_dual, total, trace


def shifts(a, b):
    a0, b0 = one(2, 0)[0], one(1, 1)[0]
    return a/a0, (2*a-b)/(2*a0-b0)


def bernoulli(n):
    b = [F(1)]
    for j in range(1, n+1):
        b.append(-sum(comb(j+1, k)*b[k] for k in range(j))/(j+1))
    return b


class Checks(TestCase):
    def test_invariants(self):
        a, b = shifts(total(2, 0)[1], total(1, 1)[1])
        self.assertEqual((a, b), (F(40, 9), F(1315, 252)))
        self.assertEqual(b-a, F(65, 84))
        self.assertEqual((7*b-4*a)/3, F(25, 4))
        # Ajjath, Chaubey and Shao (2.22), (2.23), with a common -i M.
        self.assertEqual(-F(1, 15)*(7*b-4*a)/3, -F(5, 12))
        self.assertEqual(F(11, 45)*(7*b+4*a)/11, F(391, 324))
        self.assertEqual(one(2, 0)[0], F(-1, 45))
        self.assertEqual(one(1, 1)[0], F(1, 9))

    def test_raw_propagator(self):
        for n in (2, 3):
            for x, y in ((1, 0), (1, 4), (1, 1)):
                expected = raw(n, x, y)
                p = [bare(n-j, j, 1) for j in range(n+1)]
                self.assertEqual(p, p[::-1])
                self.assertEqual(expected, tuple(sum(x**(n-j)*y**j*v
                    for j, v in enumerate(row)) for row in zip(*p)))

    def test_interface(self):
        self.assertEqual(self_dual(2), ((F(1, 240), F(1, 240), 0),
                                       (F(-1, 80), F(-3, 320), F(671, 25920))))
        self.assertEqual(self_dual(3), ((F(-1, 1008), F(-11, 6048), F(-1, 1008)),
                                       (F(1, 168), F(263, 20160), F(827, 115200))))
        for args in [(0, 0), (0, 1), (-1, 3), (2, 0, -1)]:
            with self.assertRaises(ValueError):
                total(*args)

    def test_general_field(self):
        # Koers and Schmidt, hep-th/9803144 (58) in physical invariants.
        for n, coeffs in [
            (2, [F(16, 81), F(263, 162)]),
            (3, [F(1219, 2025), F(8656, 2025)]),
            (4, [F(541232, 99225), F(470912, 11025), F(3815584, 99225)]),
        ]:
            for j in range(n//2+1):
                c = sum((-1)**m*v*comb(n-2*m, j-m)
                        for m, v in enumerate(coeffs[:j+1]))
                self.assertEqual(total(n-j, j)[1], (-1)**(n+1)*c/2**(2*n-3))

    def test_self_dual(self):
        # Dunne and Schubert, hep-th/0205004 (1.5), from the digamma series.
        b = bernoulli(100)
        table = batch(50)
        geometric = bare_series(50, b)
        self.assertEqual(list(table), list(range(2, 51)))
        for n in range(2, 51):
            c = [b[2*j]/(2*j) for j in range(1, n)]
            sd2 = ((2*n-3)*c[-1]+3*sum(v*w for v, w in zip(c, c[::-1])))/4
            sd1 = (1-2*n)*b[2*n]*factorial(2*n-3)/factorial(2*n)
            a, bare2, finite = table[n]
            self.assertEqual(bare2, geometric[n])
            self.assertEqual((a[0], bare2[0], finite), (sd1, -3*(n-1)*sd1, sd2))
            if n <= 8:
                self.assertEqual(self_dual(n, 1), (a, bare2))
                ct = [insertion(n-j, j) for j in range(n+1)]
                self.assertEqual(tuple(v+sum(row)/4**n for v, row in zip(bare2, zip(*ct))),
                                 (0, sd2))

    def test_mutations(self):
        cases = [(2, 0), (1, 1)]
        correct = shifts(*(total(*ij)[1] for ij in cases))
        # Add +1/8 to z1/R. The pole and the difference of shifts survive.
        wrong_mass = shifts(*(total(*ij)[1]-one(*ij)[0]/2 for ij in cases))
        self.assertEqual(wrong_mass, tuple(c-F(1, 2) for c in correct))
        # Discard the d dependence in the trace before doing the integrals.
        wrong_trace = []
        for ij in cases:
            mass, vec = trace(*ij, d=4)
            bad = integrate(F(-1, 4)*(1+2*E)*((2+2*E)*mass+W*vec), 0)
            self.assertEqual(bad[0]+insertion(*ij)[0], 0)
            wrong_trace.append(bad[1]+insertion(*ij)[1])
        self.assertEqual(shifts(*wrong_trace), tuple(c-F(3, 2) for c in correct))
        # Removing the O(eps) one-loop term also leaves both poles unchanged.
        missing = shifts(*(total(*ij)[1]-3*one(*ij, 1)[1] for ij in cases))
        self.assertEqual(missing, tuple(c-3 for c in correct))
        # Corrupt only the cross term. A single-plane check cannot see it.
        hidden = shifts(total(2, 0)[1], 2*total(1, 1)[1])
        self.assertEqual(hidden[0], correct[0])
        self.assertNotEqual(hidden[1], correct[1])


if __name__ == "__main__":
    main(verbosity=2)
