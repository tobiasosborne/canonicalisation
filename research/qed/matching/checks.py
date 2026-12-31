"""Cross the interfaces. Reference numbers live in the checks, never in the solver."""
import csv
from fractions import Fraction as Q
import hashlib
import json
from unittest import TestCase, main

from match import ROOT, U, correction, distinct, heat, load, mul, on_shell, project, read_claim
from diagonal import batch
from sunset import self_dual


# Values in units −a²/(8π²), indexed by pair count. Keep periods independent.
EXPECTED = {
    2: (Q(2209, 122880), Q(1, 192), Q(3727, 81920), Q(-1, 120)),
    3: (Q(272707, 20643840), Q(-5, 2016), Q(-30509, 917504), Q(1, 252)),
    4: (Q(-10583339089, 317089382400), Q(1, 384), Q(31480259, 671088640), Q(-1, 240)),
}
POLES = {2: (Q(3, 160), Q(7, 256)), 3: (Q(-1, 56), Q(-727, 13440)),
         4: (Q(9, 320), Q(9677, 89600))}
LABELS = '1', 'pi^2', 'zeta3', 'pi^2*L'


def read(n):
    directory = ROOT / 'masters'
    return json.loads((directory / f'z{n}.first.json').read_text(), object_pairs_hook=distinct)


class Matching(TestCase):
    def test_lower_controls(self):
        table = batch(50)
        with (ROOT / 'selfdual' / 'coefficients.csv').open(newline='') as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual(list(map(int, (row['n'] for row in rows))), list(range(2, 51)))
        for row in rows:
            n = int(row['n'])
            one, two, finite = table[n]
            self.assertEqual((one[0], finite), (-8*Q(row['A_n']), -8*Q(row['B_n'])))
            insertion = mul((4-4*n,-2,0), U, one)
            self.assertEqual((two[0]+insertion[0], two[1]+insertion[1]), (0,finite))
            # Closed prediction independent of the two-loop evanescent term.
            p = 4-4*n
            double = 9*p*p*one[0]/32
            simple = 3*p*finite/4 + p*(Q(3*p,4)-Q(141,64))*one[0] + 9*p*p*one[1]/32
            ct = correction(n, one, two)
            self.assertEqual((-ct[-2,'1'], -ct[-1,'1']), (double, simple))

    def test_inputs(self):
        for n in (2, 3):
            self.assertEqual(load(n), heat(n))
            src = ROOT / 'background' / f'z{n}.json'
            digest = ROOT / 'masters' / f'z{n}.first.sha256'
            self.assertEqual(digest.read_text().split(), [hashlib.sha256(src.read_bytes()).hexdigest(), src.name])
            terms = json.loads(src.read_text(), object_pairs_hook=distinct)
            claim = read(n)
            self.assertEqual(set(terms), {'AABB', 'ABAB'})
            for name in terms:
                self.assertEqual(claim[name]['terms'], len(terms[name]))

    def test_poles_and_finite(self):
        for n, expected in EXPECTED.items():
            raw, lower = heat(n), self_dual(n)
            bare = project(n, raw)
            ct = correction(n, *lower)
            self.assertEqual((bare[-2,'1'], bare[-1,'1']), POLES[n])
            self.assertEqual((-ct[-2,'1'], -ct[-1,'1']), POLES[n])
            self.assertEqual(on_shell(n, raw, lower), dict(zip(LABELS, expected)))

    def test_poles_do_not_certify_finite_terms(self):
        for n in EXPECTED:
            one, two = self_dual(n)
            raw = heat(n)
            good = on_shell(n, raw, (one,two))
            bad = on_shell(n, raw, (one, (two[0],two[1],0)))
            self.assertEqual(good['1'] - bad['1'], (4-4*n)*U[0]*two[2])
            self.assertNotEqual(good, bad)
            a, b, c, z = raw['ABAB']
            raw['ABAB'] = (a,b,c+1,z)
            bad = on_shell(n, raw, (one,two))
            self.assertEqual(bad['1']-good['1'], Q(1,128*4**n))

    def test_bad_inputs(self):
        for n in (2, 3):
            one, two = self_dual(n)
            raw = load(n)
            with self.assertRaises(ArithmeticError):
                on_shell(n, {'AABB': raw['ABAB'], 'ABAB': raw['AABB']}, (one,two))
            with self.assertRaises(ArithmeticError):
                on_shell(n, raw, (one, (0,two[1],two[2])))
            with self.assertRaises(ValueError):
                read_claim({'AABB': read(n)['AABB']})
            for order, replacement in (('-3', {'1': '1'}), ('0', {'1': '0'}),
                                       ('-1', {'1': '2/2'})):
                bad = read(n)
                bad['AABB']['overGammaCubed'][order] = replacement
                with self.assertRaises(ValueError):
                    read_claim(bad)
        with self.assertRaises(ValueError):
            json.loads('{"AABB":1,"AABB":2}', object_pairs_hook=distinct)


if __name__ == '__main__':
    main(verbosity=2)
