"""Alter the inputs and the conventions. Each comparison must notice."""
import ast
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import audit
import cartesian
import projection
import tables
import uv

HERE = Path(__file__).resolve().parent
MODES, ROUTES, MINORS = audit.producers()
TABLES = tables.load()
BANANA = {n: row["B_lead"] for n, row in TABLES[0].items()}


class Independence(unittest.TestCase):
    def test_imports(self):
        """The reconstructions import the standard library and each other."""
        own = {"cartesian", "projection", "tables", "uv"}
        for name in own | {"replay"}:
            tree = ast.parse((HERE/f"{name}.py").read_text())
            found = set()
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    found |= {a.name.split(".")[0] for a in node.names}
                elif isinstance(node, ast.ImportFrom):
                    self.assertEqual(node.level, 0)
                    found.add(node.module.split(".")[0])
            self.assertLessEqual(found, set(sys.stdlib_module_names) | own)
            self.assertFalse(found & {"importlib", "runpy", "subprocess"})


class Modes(unittest.TestCase):
    def rejects(self, modes):
        with self.assertRaises(ArithmeticError):
            audit.compare_modes(modes, MODES)

    def test_altered_output(self):
        found = cartesian.modes()
        self.assertEqual(audit.compare_modes(found, MODES), 232)
        key = min(found)
        self.rejects({k: v for k, v in found.items() if k != key})
        self.rejects({**found, key: -found[key]})
        k, a, c, o, ell, m, nu = next(x for x in found if x[4] != x[5])
        swapped = {**found}
        swapped[k, a, c, o, m, ell, nu] = swapped.pop((k, a, c, o, ell, m, nu))
        self.rejects(swapped)

    def test_altered_trace(self):
        """Lose the anticommutation sign, the field orientation or a Wick term."""
        def commuting(mu, state):
            return state ^ (1 << mu//2), (mu % 2)*(1+2*((state >> mu//2) & 1))
        changes = ({"gamma": commuting},
                   {"projector": lambda mu, nu, q: 0 if mu == nu else -q if mu % 2 == 0 else q},
                   {"MATCHINGS": cartesian.MATCHINGS[:-1]})
        for change in changes:
            cartesian.covariance.cache_clear()
            with patch.multiple(cartesian, **change):
                try:
                    wrong = cartesian.modes()
                except ArithmeticError:
                    continue
                self.rejects(wrong)
        cartesian.covariance.cache_clear()
        audit.compare_modes(cartesian.modes(), MODES)


class Projection(unittest.TestCase):
    def values(self, modes=None, limit=8):
        for f in (projection.radial, projection.arc_pair):
            f.cache_clear()
        return projection.extract(projection.polynomials(modes or cartesian.modes(), limit), limit)

    def tearDown(self):
        self.assertEqual(self.values(), {n: BANANA[n] for n in range(2, 9)})

    def test_moments(self):
        """The signed dual moment needs its negative side and both factors."""
        original = projection.moment
        wrong = (lambda k, a, c, j: original(k, a, c, j) if j >= 0 else Q(0),
                 lambda k, a, c, j: original(k, a, c, j)*(-1)**k,
                 lambda k, a, c, j: original(k, c, a, j+1))
        plain = projection.jacobian
        for f in wrong:
            with patch.object(projection, "jacobian",
                              lambda k, a, c, j, h, f=f: plain(k, a, c, j, h, f)):
                self.assertNotEqual(self.values()[2], BANANA[2])

    def test_modes(self):
        modes = dict(cartesian.modes())
        for rank in range(3):
            key = next(k for k in sorted(modes) if k[0] == rank)
            self.assertNotEqual(self.values({**modes, key: modes[key]+1}),
                                {n: BANANA[n] for n in range(2, 9)})

    def test_precision(self):
        rows = projection.polynomials(cartesian.modes(), 8)
        with self.assertRaises(ValueError):
            projection.extract([row[:-1] for row in rows], 8)
        with self.assertRaises(ValueError):
            projection.extract(rows, 9)
        for bad in (1, 2.0, True):
            with self.assertRaises(ValueError):
                projection.polynomials(cartesian.modes(), bad)


class Ultraviolet(unittest.TestCase):
    def rejects(self, routes):
        with self.assertRaises(ArithmeticError):
            uv.compare_routes(routes)

    def test_routes(self):
        uv.compare_routes(ROUTES)
        # Leave out one contraction, or the spectator axes on its long slash.
        both = ((0, 2), (1, 3))
        self.rejects({k: v for k, v in ROUTES.items() if tuple(p[:2] for p in k[1]) != both})
        self.rejects({k: v for k, v in ROUTES.items()
                      if not (len(k[1]) == 2 and any(b == 3 and q == 0 for _, b, q in k[1]))})

    def test_signed_frequency(self):
        """An odd error cancels if the two frequency signs are added."""
        routes = deepcopy(ROUTES)
        key = next(k for k, v in routes.items() if k[1] and len(k[1]) == 1
                   and k[1][0][1] != 3 and any(s[-1] == 2 for s in v))
        row = dict(routes[key])
        s = next(s for s in row if s[-1] == 2)
        t = s[:-1]+(-2,)
        row[s], row[t] = row[s]+1, row.get(t, 0)-1
        self.rejects({**routes, key: row})

    def test_frozen_dimension(self):
        """Setting d=4 in the Clifford algebra agrees at d=4 and nowhere else."""
        plain = uv.expected
        with patch.object(uv, "expected", lambda d: plain(4)):
            with self.assertRaisesRegex(ArithmeticError, "d=5"):
                audit.compare_parent()

    def test_minors(self):
        data = uv.all_masks()
        uv.compare_minors(data, MINORS)
        for mark in data:
            bad = deepcopy(data)
            key = min(bad[mark])
            bad[mark][key] *= -1
            with self.assertRaises(ArithmeticError):
                uv.compare_minors(bad, MINORS)
        # Losing the longest times of the determinant changes the census.
        bad = deepcopy(data)
        bad[()] = {k: v for k, v in bad[()].items() if k[0] & 48 != 0}
        with self.assertRaises(ArithmeticError):
            uv.faces(bad)


class Tables(unittest.TestCase):
    def rejects(self, *data, banana=None):
        with self.assertRaises((ArithmeticError, ValueError)):
            tables.verify(banana or BANANA, *data)

    def test_every_entry(self):
        """A change of any stored number in any file is rejected."""
        tables.verify(BANANA, *TABLES)
        count = 0
        for i, rows in enumerate(TABLES):
            for n in rows:
                for key, value in rows[n].items():
                    # Ar and R0 are inputs of this audit. See the last test.
                    if value is None or (i, key) == (1, "Ar"):
                        continue
                    data = list(TABLES)
                    data[i] = {**rows, n: {**rows[n], key: value+1}}
                    if i == 3 and key == "R0" and rows[n]["R"] is None:
                        continue
                    self.rejects(*data)
                    count += 1
        print(f"{count} altered table entries rejected")
        for n in (2, tables.LAST):
            self.rejects(*TABLES, banana={**BANANA, n: BANANA[n]+1})
        self.rejects(*TABLES, banana={n: v for n, v in BANANA.items() if n != 50})

    def test_coverage(self):
        """Longer streams are accepted only when the sequence follows."""
        raw, adjacent, exchange, sequence, stream = TABLES
        last = max(stream)
        self.rejects(raw, adjacent, exchange, sequence, {n: r for n, r in stream.items() if n != last})
        self.rejects(raw, adjacent, exchange, sequence, {n: r for n, r in stream.items() if n != 5})
        if last < tables.LAST:
            n = last+1
            row = sequence[n]
            more = {**stream, n: {"Xd": row["Xd"], "Xs": row["Xs"], "Xr": Q(1)}}
            self.rejects(raw, adjacent, exchange, sequence, more)
            full = {**row, "Xr": Q(1), "R": row["R0"]+Q(1, 128*4**n)}
            tables.verify(BANANA, raw, adjacent, exchange, {**sequence, n: full}, more)

    def test_files(self):
        """Parse errors, gaps and unreduced fractions are not repaired."""
        text = (tables.ROOT/"matching/streamed.csv").read_text()
        lines = text.splitlines()
        columns = "Xd,Xs,Xr"
        bad = {"gap": lines[:3]+lines[4:], "header": ["n,Xs,Xd,Xr"]+lines[1:],
               "fraction": [lines[0], lines[1].replace("-32/5", "-64/10")]+lines[2:],
               "blank": [lines[0], lines[1].rsplit(",", 1)[0]+","]+lines[2:],
               "short": lines[:5]}
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/"streamed.csv"
            path.write_text(text)
            self.assertEqual(tables.read(path, columns, None), TABLES[4])
            for name, rows in bad.items():
                self.assertNotEqual(rows, lines, name)
                path.write_text("\n".join(rows)+"\n")
                with self.assertRaises(ValueError, msg=name):
                    tables.read(path, columns, None)

    def test_not_covered(self):
        """One consistent change of Xr passes. This audit does not compute it."""
        raw, adjacent, exchange, sequence, stream = deepcopy(TABLES)
        for rows in (exchange, sequence, stream):
            rows[3]["Xr"] += 1
        sequence[3]["R"] += Q(1, 128*4**3)
        tables.verify(BANANA, raw, adjacent, exchange, sequence, stream)


if __name__ == "__main__":
    unittest.main()
