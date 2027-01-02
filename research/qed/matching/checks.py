"""Cross the interfaces. Reference numbers live in the checks, never in the solver."""
import csv
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main

from match import (BLIND, LAST, MOMENTUM, ROOT, U, assemble,
                   coefficients, correction, distinct, heat, load, matched, mul,
                   on_shell, project, read_claim, read_rows)
import bridge
from diagonal import batch
from sunset import self_dual


# Values in units −a²/(8π²), indexed by pair count. Keep periods independent.
EXPECTED = {
    2: (Q(2209, 122880), Q(1, 192), Q(3727, 81920), Q(-1, 120)),
    3: (Q(272707, 20643840), Q(-5, 2016), Q(-30509, 917504), Q(1, 252)),
    4: (Q(-10583339089, 317089382400), Q(1, 384), Q(31480259, 671088640), Q(-1, 240)),
    5: (Q(429455735143, 4650644275200), Q(-5, 1056), Q(-629164579, 5905580032), Q(1, 132)),
    6: (Q(-4999302981873437, 14773828504780800), Q(691, 52416),
        Q(11074367664103, 31267361914880), Q(-691, 32760)),
}
POLES = {2: (Q(3, 160), Q(7, 256)), 3: (Q(-1, 56), Q(-727, 13440)),
         4: (Q(9, 320), Q(9677, 89600)), 5: (Q(-3,44), Q(-44003,147840)),
         6: (Q(691,2912), Q(30301891,26906880))}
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
        for n in MOMENTUM:
            self.assertEqual(load(n), heat(n))
            src = ROOT / 'background' / f'z{n}.json'
            digest = ROOT / 'masters' / f'z{n}.first.sha256'
            self.assertEqual(digest.read_text().split(), [hashlib.sha256(src.read_bytes()).hexdigest(), src.name])
            terms = json.loads(src.read_text(), object_pairs_hook=distinct)
            claim = read(n)
            self.assertEqual(set(terms), {'AABB', 'ABAB'})
            for name in terms:
                self.assertEqual(claim[name]['terms'], len(terms[name]))

    def test_exact_bridge(self):
        for n in MOMENTUM:
            data = read(n)
            for name, key in bridge.SECTORS.items():
                masters = data[key]['masters']
                weights = [(masters[k]['num'], masters[k]['den']) for k in "TMN"]
                row = bridge.fetch(n)[name]
                bridge.compare(weights, row)
                for i,(p,d) in enumerate(row):
                    # Perturb the numerator well above the leading denominator
                    # power. This leaves both poles and the finite term intact.
                    altered = list(row)
                    altered[i] = (p+[0]*(len(d)+7)+[1],d)
                    self.assertEqual(bridge.project(altered),bridge.project(row))
                    with self.assertRaises(ArithmeticError):
                        bridge.compare(weights,altered)
        with self.assertRaises(ZeroDivisionError):
            bridge.checked(([1],[0]))
        with self.assertRaises(ArithmeticError):
            bridge.jet(([1],[0,0,1]),-1)

    def test_poles_and_finite(self):
        self.assertEqual(set(BLIND), set(EXPECTED))
        for n, expected in EXPECTED.items():
            raw, lower = heat(n), self_dual(n)
            bare = project(n, raw)
            ct = correction(n, *lower)
            self.assertEqual((bare[-2,'1'], bare[-1,'1']), POLES[n])
            self.assertEqual((-ct[-2,'1'], -ct[-1,'1']), POLES[n])
            self.assertEqual(on_shell(n, raw, lower), dict(zip(LABELS, expected)))
            self.assertEqual(matched(n)[2], dict(zip(LABELS, expected)))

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

    def test_complete(self):
        table = coefficients()
        self.assertEqual(list(table), list(range(2, LAST+1)))
        for n, row in table.items():
            self.assertEqual(8*row.pi2 + 5*row.pi2_log2, 0)
            self.assertEqual(set(row.finite()), set(LABELS))
        # Fixed-dimension blind predictions at the first two higher orders.
        self.assertEqual(table[7].finite()["1"], Q(85252995186870793,52003876336828416))
        self.assertEqual(table[8].zeta, Q(3742668261104954171,382805968326492160))

    def test_projection_mutations(self):
        table = batch(LAST)
        cuts = read_rows(ROOT/'crossed'/'coefficients.csv', LAST,
                         "n,G_lead,B_lead,X_zeta3")
        adjacent = read_rows(ROOT/'adjacent'/'bare.txt', LAST)
        crossed = read_rows(ROOT/'matching'/'streamed.csv', LAST, "n,Xd,Xs,Xr")
        for n in range(2, LAST+1):
            values = [adjacent[n], cuts[n], (*crossed[n], cuts[n][2])]
            for k, row in enumerate(values):
                for j in range(len(row)):
                    if k != 1 and j == 2 and n not in BLIND:
                        # No pole sees a finite term. test_finite_term treats
                        # the crossed one. For the adjacent one see
                        # adjacent/replay.py, which works modulo a prime.
                        continue
                    damaged = values.copy()
                    damaged[k] = row[:j]+(row[j]+1,)+row[j+1:]
                    with self.assertRaises(ArithmeticError):
                        assemble(n, table[n], *damaged)

    def test_finite_term(self):
        """A wrong finite term keeps every pole. Only the other integral sees it.

        The saved four-dimensional values never enter the sequence.
        """
        lines = (ROOT/'crossed'/'bulk'/'frozen.txt').read_text().splitlines()
        second = {int(n): Q(x) for n, x in map(str.split, lines)}
        cuts = read_rows(ROOT/'crossed'/'coefficients.csv', LAST,
                         "n,G_lead,B_lead,X_zeta3")
        adjacent = read_rows(ROOT/'adjacent'/'bare.txt', LAST)
        table = coefficients()
        self.assertEqual({n: row.x_rational for n, row in table.items()}, second)
        for n, lower in batch(LAST).items():
            good = table[n]
            wrong = (good.x_double, good.x_simple, good.x_rational+1, cuts[n][2])
            if n in BLIND:
                # Here the matching itself holds a second value.
                with self.assertRaisesRegex(ArithmeticError, "coordinate-space"):
                    assemble(n, lower, adjacent[n], cuts[n], wrong)
                continue
            bad = assemble(n, lower, adjacent[n], cuts[n], wrong)
            self.assertEqual(bad.finite()['1']-good.finite()['1'], good.weight)
            self.assertNotEqual(bad.x_rational, second[n])

    def test_pinned_input_shape(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"bare.txt"
            for bad in ("", "2 1 1 1 1", "2 1 1 1 1\n2 1 1 1 1",
                        "2 1 1 1 1\n3 1 1 2/2 1", "3 1 1 1 1\n2 1 1 1 1",
                        "2 1 1 1 1\n3 1 1 1", "2 1 1 1 1\n3 1 1 1 1\n4 1 1 1 1"):
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    read_rows(path, 3)

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            matched(LAST+1)
        for n in MOMENTUM:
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
