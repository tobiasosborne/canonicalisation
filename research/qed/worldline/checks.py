"""Exact controls for the raw series. External calculations enter only in comparisons."""
from fractions import Fraction as Q
from pathlib import Path
import sys
from unittest import TestCase, main
from unittest.mock import patch

import oracle
import worldline as wl


def combine(a, left, b, right):
    return tuple(tuple(a*x+b*y for x, y in zip(l, r, strict=True))
                 for l, r in zip(left, right, strict=True))


class Worldline(TestCase):
    def test_quartic(self):
        pure, mixed = wl.quartic()
        self.assertEqual(pure, ((Q(-1, 45), Q(-1, 45), 0),
                                (Q(1, 15), Q(73, 810), Q(323, 9720))))
        self.assertEqual(mixed, ((Q(1, 9), Q(1, 9), 0),
                                 (Q(-1, 3), Q(-107, 324), Q(169, 486))))
        a, b = wl.finite(2, pure), wl.finite(2, mixed)
        x, y = pure[0][0], mixed[0][0]
        self.assertEqual((a/x, (2*a-b)/(2*x-y)), (Q(40, 9), Q(1315, 252)))

    def test_original_traces(self):
        for n in (2, 3):
            pure = wl.batch(n, 1)[n]
            mixed = combine(Q(4**n, n-1), wl.batch(n)[n], Q(-2, n-1), pure)
            # At degrees 2 and 3 symmetry leaves just one mixed coefficient.
            for x, y in ((1, 0), (1, 1), (1, 2)):
                m = sum(x**(2*i)*y**(2*n-2*i) for i in range(1, n))
                self.assertEqual(oracle.raw(n, x, y),
                                 combine(x**(2*n)+y**(2*n), pure, m, mixed))

    def test_coincidences(self):
        # sinh(y/2)/sinh(y) = 1/(2 cosh(y/2)). Dropping the extra y loses this term.
        self.assertEqual(oracle.eigen(2, 1, Q(1, 2))[2][-1], Q(5, 768))
        for t in (Q(1), Q(-1)):
            for b in (-1, 1):
                _, c, g, g0, f, f0 = oracle.eigen(4, b, t)
                self.assertFalse(any(c))
                self.assertEqual(g-g0, oracle.unit(4)*t)
                # On the positive interval the cut at u=1 reverses the fermion sign.
                self.assertEqual(f*t-f0, oracle.unit(4)*t)
                self.assertFalse(any(oracle.last(g, g0, f, f0, 2)))
                self.assertTrue(any(oracle.last(g, g0, f, f0, 1)))
        self.assertEqual(oracle.raw(2, 1, 1, factor=1)[1][0], Q(-1, 30))

    def test_support(self):
        _, delta, blocks = wl.traces(4, 2)
        for power in (0, 1):
            bad = delta.copy()
            bad[2] = wl.Row((0,)*power+(1,))
            with self.assertRaises(ArithmeticError):
                list(wl.layers(bad, blocks))
        blocks[0][1] = wl.ONE
        with self.assertRaises(ArithmeticError):
            list(wl.layers(delta, blocks))

    def test_spectators_and_sign(self):
        good = wl.batch(2)[2]
        _, v = good
        det, delta, (a, b, _) = wl.traces(2, 2)
        zeros = [wl.Row(())]*3
        with patch.object(wl, 'traces', return_value=(det, delta, (a, zeros, zeros))):
            wrong = wl.batch(2)[2]
        self.assertEqual(wrong[1][0], v[0])
        self.assertNotEqual(wrong[1][1:], v[1:])
        with patch.object(wl, 'traces', return_value=(det, delta, (a, b, zeros))):
            omitted = wl.batch(2)[2]
        self.assertEqual(omitted[1][0], v[0])
        self.assertNotEqual(omitted[1][1], v[1])
        with self.assertRaises(ArithmeticError):
            wl.finite(2, (good[0], tuple(-x for x in v)))

    def test_quadratic_spectator(self):
        # Drop only the square of d-4 after interpolating the unintegrated traces.
        sample = oracle.sample

        def linear(*args):
            a, b, _ = sample(*args)
            return oracle.Series((a, b, 0))

        for n in (2, 3):
            u, v = wl.batch(n)[n]
            with patch.object(oracle, 'sample', linear):
                _, wrong = oracle.raw(n, 1, 1)
            self.assertEqual(tuple(x/4**n for x in wrong), (*v[:2], v[2]-u[0]))

    def test_invalid_requests(self):
        for args in ((1,), (2, 3), (2, True), (2, 1, -1), (2.5,), (3, 2, 1.5)):
            with self.assertRaises(ValueError):
                wl.batch(*args)


class Comparison(TestCase):
    """Only these checks need the neighbouring research programmes."""

    def test_bare_and_matching(self):
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'matching'))
        import match
        import diagonal
        import sunset

        table = wl.batch(50)
        reference = diagonal.batch(50)
        self.assertEqual(list(table), list(range(2, 51)))
        for n, pair in table.items():
            self.assertEqual((*pair, wl.finite(n, pair)), reference[n], n)

        for n in (2, 3, 4):
            one, two = table[n]
            raw = match.heat(n)
            result = match.on_shell(n, raw, (one, two))
            self.assertEqual(result, match.on_shell(n, raw, sunset.self_dual(n)))
            # Changing either last entry leaves both three-loop poles intact.
            for du, dv in ((1, 0), (0, 1)):
                changed = (one[:2]+(one[2]+du,), two[:2]+(two[2]+dv,))
                self.assertEqual(wl.finite(n, changed), wl.finite(n, table[n]))
                shift = match.on_shell(n, raw, changed)['1'] - result['1']
                p = 4-4*n
                self.assertEqual(shift, Q(9*p*p, 32)*du - Q(3*p, 4)*dv)
                self.assertNotEqual(shift, 0)

        for n, pair in wl.batch(5, depth=4).items():
            self.assertEqual(pair, sunset.self_dual(n, 4))
        for n, pair in wl.batch(5, 1, depth=4).items():
            self.assertEqual(pair, (sunset.one(n, 0, 5), sunset.bare(n, 0, 4)))
        for (i, j), pair in zip(((2, 0), (1, 1)), wl.quartic(0)):
            self.assertEqual(pair, (sunset.one(i, j, 1), sunset.bare(i, j, 0)))


if __name__ == "__main__":
    main(verbosity=2)
