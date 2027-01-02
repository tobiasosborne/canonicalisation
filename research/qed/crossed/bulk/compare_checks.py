"""Altered inputs that the stream comparison must refuse."""

from fractions import Fraction as Q
import sys
import unittest

import compare
import table

sys.path.insert(0, str(compare.QED / "exchange"))
from simplex import lower_difference, ref

sys.path.pop(0)


class Mutations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.bulk = table.read()
        cls.shifts = compare.conversions()
        cls.zeta = compare.periods()
        cls.stream = compare.streams()

    def refuse(self, reason, call, *args):
        with self.assertRaisesRegex(ArithmeticError, reason):
            call(*args)

    def predict(self, **change):
        inputs = {"bulk": self.bulk, "shifts": self.shifts, "zeta": self.zeta}
        return compare.predict(**(inputs | change))

    def altered(self, n, key, value):
        return self.bulk | {n: self.bulk[n] | {key: value}}

    def test_accepts(self):
        seen = compare.compare(self.predict(), self.stream)
        self.assertEqual(seen, list(compare.ORDERS))
        self.assertEqual([row[1] for row in self.stream if row[0] == 50],
                         ["streamed.csv", "hundred.txt"])

    def test_finite_part(self):
        # The poles and both periods stay correct. Only the stream sees it.
        for n in (2, 17, 50):
            row = self.predict(bulk=self.altered(n, (0, 0), self.bulk[n][0, 0] + 1))
            self.refuse("X_r", compare.compare, row, self.stream)
        # Each stored row by itself, with correct poles.
        good = self.predict()
        for i, (n, source, double, simple, x, zeta) in enumerate(self.stream):
            stream = [*self.stream]
            stream[i] = (n, source, double, simple, x + 1, zeta)
            self.refuse(f"X_r.*{source}.*{n}", compare.compare, good, stream)
        # An arc shift from the wrong order has the same effect.
        row = list(self.shifts[9])
        row[2] = self.shifts[8][2]
        shifts = self.shifts | {9: tuple(row)}
        self.refuse("X_r", compare.compare, self.predict(shifts=shifts), self.stream)

    def test_periods_and_poles(self):
        for n in (2, 45, 50):
            for key, reason in (
                ((0, 2), "zeta"),
                ((0, 3), "cut"),
                ((-1, 0), "pole"),
                ((-2, 0), "pole"),
            ):
                with self.subTest(n=n, key=key):
                    bulk = self.altered(n, key, 0)
                    with self.assertRaisesRegex(ArithmeticError, reason):
                        self.predict(bulk=bulk)

    def test_shifted_order(self):
        bulk = {n: self.bulk[max(n - 1, 2)] for n in self.bulk}
        self.refuse("pole", lambda: self.predict(bulk=bulk))
        # Shift the rational column alone, leaving all the other tests green.
        bulk = {
            n: row | {(0, 0): self.bulk[max(n - 1, 2)][0, 0]}
            for n, row in self.bulk.items()
        }
        self.refuse("X_r", compare.compare, self.predict(bulk=bulk), self.stream)
        stream = [(n + 1, *row) for n, *row in self.stream]
        self.refuse("double", compare.compare, self.predict(), stream)

    def test_missing_row(self):
        for name in ("bulk", "shifts", "zeta"):
            rows = dict(getattr(self, name))
            del rows[33]
            self.refuse("missing", lambda: self.predict(**{name: rows}))
        self.refuse("no stream", compare.compare, self.predict(), [])

    def test_shared_sunset(self):
        """An error in the common two-loop jet V_1 is invisible here."""
        for n in (2, 3):
            one, two, _ = compare.lower(n)[n]
            wrong = (*two[:2], two[2] + Q(1, 7))
            arc = [compare.projection(n, one, v)[2] for v in (two, wrong)]
            edges = ref.edge_rows(2 * n)
            stream = [lower_difference(n, edges, {n: (one, v)}) for v in (two, wrong)]
            self.assertEqual(arc[1] - arc[0], Q(64 * 4**n, 7))
            self.assertEqual(stream[1] - stream[0], arc[1] - arc[0])

    def test_table_text(self):
        source = table.PATH.read_text()
        lines = source.splitlines(keepends=True)
        self.refuse("incomplete", table.read, "".join(lines[:-1]))
        self.refuse("malformed", table.read, "".join(lines[:20] + lines[21:]))
        swapped = lines[:20] + lines[21:19:-1] + lines[22:]
        self.refuse("malformed", table.read, "".join(swapped))
        # One changed digit parses but is either noncanonical or a wrong value.
        row = lines[30].split(",")
        digit = str((int(row[3][-1]) + 1) % 10)
        row[3] = row[3][:-1] + digit
        text = "".join(lines[:30] + [",".join(row)] + lines[31:])

        def replay():
            compare.compare(self.predict(bulk=table.read(text)), self.stream)

        self.refuse("noncanonical|X_r", replay)
        saved = (compare.HERE / "frozen.txt").read_bytes()
        self.refuse("frozen", compare.frozen, saved[:-1])


if __name__ == "__main__":
    unittest.main()
