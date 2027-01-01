"""Recompute both columns, check all labels and reject noncanonical tables."""

from pathlib import Path
import sys
import unittest
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial, prod

from coefficients import coefficients, csv_rows
from cutoff import cutoff
from helicity import binary_sum, labelled, pairing_sum


def reference(last):
    rows = ["n,A_n,B_n\n"]
    for n, a, b, d, ct in cutoff(last):
        if d != ct:
            raise ValueError(f"unsubtracted UV logarithm at n={n}")
        rows.append(f"{n},{a},{b}\n")
    return "".join(rows).encode("ascii")


def compare(payload, expected):
    if payload != expected:
        raise ValueError("expected the complete canonical coefficient table")


def verify(path, last):
    expected = reference(last)
    compare(path.read_bytes(), expected)
    compare("".join(csv_rows(last)).encode("ascii"), expected)


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def dot(p, q):
    # Polarisation of the determinant on 2x2 matrices in row-major order.
    return (p[0]*q[3] + p[3]*q[0] - p[1]*q[2] - p[2]*q[1]) * Q(1, 2)


def wave(lam, tilde, ref):
    k = tuple(x*y for x in lam for y in tilde)
    # e is sqrt(2) times the unit polarisation vector.
    e = tuple(Q(2*x*y, det(ref, lam)) for x in ref for y in tilde)
    return k, e


def contract(p, q):
    k, e = p
    l, f = q
    return dot(k, l)*dot(e, f) - dot(k, f)*dot(e, l)


def expand(waves):
    # Direct expansion of (F_tot · F_tot)^n. Every slot receives a distinct leg.
    n = len(waves)//2
    g = [[contract(x, y) for y in waves] for x in waves]
    return sum(prod(g[i][j] for i, j in zip(p[::2], p[1::2]))
               for p in permutations(range(2*n)))


def matchings(legs):
    if not legs:
        yield 1
    else:
        for i in range(1, len(legs)):
            for sub in matchings(legs[1:i] + legs[i+1:]):
                yield det(legs[0], legs[i])**2 * sub


class Replay(unittest.TestCase):
    def test_table(self):
        verify(Path(__file__).with_name("coefficients.csv"), 50)

    def test_corruption(self):
        # Exercise the actual byte verifier with targeted structural and value faults.
        good = reference(50)
        rows = good.splitlines(keepends=True)
        for bad in (good[:-1], good + rows[-1], good.replace(b"-", b"", 1),
                    good.replace(b"5/1536", b"6/1536"), good.replace(b"1/1920", b"2/3840"),
                    good.replace(b"3,", b"4,", 1), good.replace(b"A_n,B_n", b"B_n,A_n"),
                    b"".join(rows[:-1]), b"".join(rows[:1]+rows[:0:-1])):
            with self.assertRaises(ValueError):
                compare(bad, good)
        # One independent single-byte mutation in each field of every row.
        for i, row in enumerate(rows[1:], 1):
            parts = row.split(b",")
            for j, field in enumerate(parts):
                mutated = parts.copy()
                mutated[j] = b"0" + field
                with self.assertRaises(ValueError):
                    compare(b"".join(rows[:i]+[b",".join(mutated)]+rows[i+1:]), good)
        with self.assertRaises(ValueError):
            list(coefficients(1))

    def test_projected_four_photon(self):
        _, a, b = next(coefficients(2))
        self.assertEqual(a, (1 - Q(7, 4)) / 1440)
        self.assertEqual(b, (Q(40, 9) - Q(7, 4)*Q(1315, 252)) / 1440)
        # A wrong finite mass shift still cancels the logarithm.
        _, _, wrong, d, ct = next(cutoff(2, finite=Q(7, 6)))
        self.assertEqual(d, ct)
        self.assertNotEqual(d, 0)
        self.assertEqual(wrong - b, -ct / 3)
        self.assertNotEqual(wrong, b)

    def test_amplitude_convention(self):
        # π² times the spinor 1PI column in 1807.10697, Table 1.
        published = [Q(5,192), Q(7,960), Q(2221,403200), Q(317,40320)]
        phased = [-8*(-1)**n*b for n, _, b in coefficients(5)]
        self.assertEqual(phased, published)
        self.assertNotEqual(phased[1], -8 * list(coefficients(3))[-1][2])
        # Test both the printed bridge and the corrected constant-field square.
        _, a, _ = next(coefficients(2))
        bridge = 8 * 32 * a**2
        self.assertEqual(bridge, Q(1, 14400))
        self.assertNotEqual(phased[1], Q(107, 14400))
        self.assertNotEqual(phased[1], published[1] + bridge)

    def test_waves(self):
        for left, right in (
            ([(-1,-1), (-1,1), (1,0), (0,1)], [(1,0), (0,1), (1,1), (1,-1)]),
            ([(-4,-5), (-2,1), (1,0), (0,1), (1,1), (1,1)],
             [(1,0), (0,1), (1,1), (2,-2), (1,3), (2,-2)]),
        ):
            n = len(left)//2
            waves = [wave(l, t, (2+i, 1)) for i, (l, t) in enumerate(zip(left, right))]
            self.assertTrue(all(sum(c) == 0 for c in zip(*(k for k, _ in waves))))
            for k, e in waves:
                self.assertEqual((dot(k,k), dot(e,e), dot(k,e)), (0,0,0))
            for i, j in combinations(range(2*n), 2):
                self.assertEqual(contract(waves[i], waves[j]), det(right[i], right[j])**2)
            raw = expand(waves)
            self.assertNotEqual(raw, 0)
            self.assertEqual(raw, expand([wave(l, t, (7, -1)) for l, t in zip(left, right)]))
            for i, (k, _) in enumerate(waves):
                self.assertEqual(expand(waves[:i]+[(k, k)]+waves[i+1:]), 0)
            _, a, b = list(coefficients(n))[-1]
            for coeff in a, b:
                self.assertEqual(labelled(right, coeff), (-1)**n * raw * coeff)
                self.assertNotEqual(labelled(right, coeff), raw * coeff / 2)
            if n == 2:
                self.assertEqual((raw, labelled(right, a), labelled(right, b)),
                                 (48, Q(-1,40), Q(-5,32)))
            else:
                self.assertNotEqual(labelled(right, a), raw * a)

    def test_hundred_photons(self):
        # Distinct projective spinors. Momentum conservation is possible by
        # solving the two independent linear constraints on each undotted row.
        legs = [(1, i) for i in range(1, 101)]
        cubic = pairing_sum(legs)
        self.assertGreater(cubic, 0)
        self.assertEqual(binary_sum(legs), cubic)
        # SL(2) shear followed by a rescaling of the first spinor only.
        moved = [(u+3*v, v) for u, v in legs]
        moved[0] = tuple(Q(z, 7) for z in moved[0])
        self.assertEqual(binary_sum(moved), Q(cubic, 49))
        _, a, b = list(coefficients(50))[-1]
        for c in a, b:
            self.assertEqual(labelled(legs, c), 2**50 * factorial(50) * cubic * c)

    def test_weighted_matchings(self):
        for n in range(1, 6):
            legs = [(i-1, i*i+2) for i in range(2*n)]
            weights = list(matchings(legs))
            self.assertEqual(len(weights), factorial(2*n) // (2**n * factorial(n)))
            self.assertEqual(pairing_sum(legs), sum(weights))
            self.assertEqual(binary_sum(legs), sum(weights))
            self.assertEqual(pairing_sum(reversed(legs)), sum(weights))
        self.assertEqual(pairing_sum([(1, 0), (0, 1)] * 50), factorial(50))
        self.assertEqual(pairing_sum([(1, 1)] * 100), 0)
        self.assertEqual(pairing_sum([(1, 0)] * 5), 0)
        with self.assertRaises(ValueError):
            labelled([(1, 0)] * 5, Q(1))


if __name__ == "__main__":
    if len(sys.argv) == 3:
        verify(Path(sys.argv[1]), int(sys.argv[2]))
    else:
        unittest.main(verbosity=2)
