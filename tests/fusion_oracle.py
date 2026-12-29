#!/usr/bin/env python3
"""Independent checks of the tables printed by examples/fusion.rs.

Run with

    cargo run --locked --example fusion -- --tables | python3 tests/fusion_oracle.py

The fusion rules, the expected F-symbols and every pentagon are rebuilt here
from the definitions. Scalars are pairs of Python fractions, so no width limit
applies. Nothing is imported from the Rust crate.
"""

import itertools
import sys
from fractions import Fraction

ZERO = (Fraction(0), Fraction(0))
ONE = (Fraction(1), Fraction(0))
HALF_ROOT = (Fraction(0), Fraction(1, 2))


def times(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def plus(x, y):
    return (x[0] + y[0], x[1] + y[1])


def negative(x):
    return (-x[0], -x[1])


class Rules:
    """Charges are pairs (electric, magnetic). A defect has a species bit."""

    def __init__(self, rank):
        objects = {
            3: [(0, 0), (1, 1), "+"],
            6: [(0, 0), (1, 1), "+", (1, 0), (0, 1), "-"],
        }
        self.objects = objects[rank]
        self.rank = rank
        labels = range(rank)
        self.vertices = {
            (a, b, c) for a in labels for b in labels for c in labels if self.fuses(a, b, c)
        }
        self.channels = {
            (a, b): [c for c in labels if (a, b, c) in self.vertices]
            for a in labels
            for b in labels
        }

    def defect(self, a):
        return isinstance(self.objects[a], str)

    def magnetic(self, a):
        return self.objects[a][1]

    def parity(self, a):
        """The species changes with fusion by e or m, but not by their pair."""
        value = self.objects[a]
        return int(value == "-") if self.defect(a) else sum(value) % 2

    def fuses(self, a, b, c):
        defects = [self.defect(x) for x in (a, b, c)]
        if sum(defects) % 2:
            return False
        if sum(defects) == 0:
            x, y, z = (self.objects[i] for i in (a, b, c))
            return all((x[i] + y[i] + z[i]) % 2 == 0 for i in (0, 1))
        return sum(self.parity(x) for x in (a, b, c)) % 2 == 0

    def moves(self):
        for a, b, c in itertools.product(range(self.rank), repeat=3):
            for e in self.channels[a, b]:
                for d in self.channels[e, c]:
                    for f in self.channels[b, c]:
                        if (a, f, d) in self.vertices:
                            yield a, b, c, d, e, f

    def printed(self, move, sign):
        """Equations (615) to (617) of arXiv:1410.4540."""
        a, b, c, d, e, f = move
        pattern = (self.defect(a), self.defect(b), self.defect(c))
        if pattern == (False, True, False):
            return negative(ONE) if self.magnetic(a) * self.magnetic(c) else ONE
        if pattern == (True, False, True):
            return negative(ONE) if self.magnetic(b) * self.magnetic(d) else ONE
        if pattern == (True, True, True):
            flip = (sign < 0) ^ bool(self.magnetic(e) * self.magnetic(f))
            return negative(HALF_ROOT) if flip else HALF_ROOT
        return ONE

    def pentagons(self, table):
        """Returns the number of scalar equations and of failures."""
        total = failures = 0
        for a, b, c, d in itertools.product(range(self.rank), repeat=4):
            left = [
                (e, f, t)
                for e in self.channels[a, b]
                for f in self.channels[e, c]
                for t in self.channels[f, d]
            ]
            right = [
                (g, h, t)
                for g in self.channels[c, d]
                for h in self.channels[b, g]
                for t in self.channels[a, h]
            ]
            for e, f, t in left:
                for g, h, end in right:
                    if t != end:
                        continue
                    total += 1
                    short = times(
                        table.get((e, c, d, t, f, g), ZERO),
                        table.get((a, b, g, t, e, h), ZERO),
                    )
                    long = ZERO
                    for j in self.channels[b, c]:
                        route = [(a, b, c, f, e, j), (a, j, d, t, f, h), (b, c, d, h, j, g)]
                        if all(move in table for move in route):
                            x, y, z = (table[move] for move in route)
                            long = plus(long, times(times(x, y), z))
                    failures += short != long
        return total, failures

    def lattice_rank(self, prime):
        """The rank modulo a prime of the vertex exponents of all F-symbols."""
        index = {vertex: i for i, vertex in enumerate(sorted(self.vertices))}
        pivots = {}
        for a, b, c, d, e, f in self.moves():
            row = [0] * len(index)
            for vertex, exponent in (((a, b, e), 1), ((e, c, d), 1), ((b, c, f), -1), ((a, f, d), -1)):
                row[index[vertex]] += exponent
            row = [x % prime for x in row]
            for column, pivot in sorted(pivots.items()):
                if row[column]:
                    factor = row[column]
                    row = [(x - factor * y) % prime for x, y in zip(row, pivot)]
            column = next((i for i, x in enumerate(row) if x), None)
            if column is not None:
                inverse = pow(row[column], -1, prime)
                pivots[column] = [x * inverse % prime for x in row]
        return len(pivots)

    def count(self, word):
        counts = [1] + [0] * (self.rank - 1)
        for label in word:
            after = [0] * self.rank
            for start, value in enumerate(counts):
                for channel in self.channels[start, label]:
                    after[channel] += value
            counts = after
        return counts


def ising_classes(prime):
    """Finds every invertible pentagon solution over a prime field in a fixed gauge.

    Symbols with a unit leg are one, as are three further gauge-fixed symbols.
    The search assigns the other eleven and discards a partial assignment once
    an equation with known symbols fails. Returns the values of F^{sss}_s[0, 0].
    """
    ring = Rules(3)
    one, psi, sigma = range(3)
    known = {move: 1 for move in ring.moves() if one in move[:3]}
    known[psi, psi, sigma, sigma, one, sigma] = 1
    known[psi, sigma, sigma, one, sigma, psi] = 1
    known[sigma, psi, sigma, one, sigma, sigma] = 1
    unknown = [move for move in ring.moves() if move not in known]
    assert len(unknown) == 11
    admissible = set(ring.moves())

    equations = []
    for a, b, c, d in itertools.product(range(3), repeat=4):
        for e, f, g, h, t in itertools.product(range(3), repeat=5):
            if (
                e in ring.channels[a, b]
                and f in ring.channels[e, c]
                and g in ring.channels[c, d]
                and h in ring.channels[b, g]
                and t in ring.channels[f, d]
                and t in ring.channels[a, h]
            ):
                short = [(e, c, d, t, f, g), (a, b, g, t, e, h)]
                routes = [
                    [(a, b, c, f, e, j), (a, j, d, t, f, h), (b, c, d, h, j, g)]
                    for j in ring.channels[b, c]
                ]
                sides = [[r for r in rs if admissible.issuperset(r)] for rs in ([short], routes)]
                equations.append(sides)
    assert len(equations) == 136

    order = {move: i for i, move in enumerate(unknown)}
    ready = [[] for _ in unknown]
    for sides in equations:
        latest = [order[m] for side in sides for route in side for m in route if m in order]
        if latest:
            ready[max(latest)].append(sides)

    def value(side):
        total = 0
        for route in side:
            product = 1
            for move in route:
                product = product * known[move] % prime
            total += product
        return total % prime

    solutions = []

    def extend(position):
        if position == len(unknown):
            solutions.append(known[sigma, sigma, sigma, sigma, one, one])
            return
        move = unknown[position]
        square = move[:4] == (sigma,) * 4
        for candidate in range(0 if square else 1, prime):
            known[move] = candidate
            if all(value(left) == value(right) for left, right in ready[position]):
                extend(position + 1)
        del known[move]

    extend(0)
    return sorted(solutions)


def scalar(fields):
    p, q, r, s = map(int, fields)
    return (Fraction(p, q), Fraction(r, s))


def read(lines):
    systems, gauges, lattices, words = {}, [], {}, []
    current = None
    for line in lines:
        kind, *fields = line.split()
        if kind == "system":
            current = {}
            systems[fields[0]] = (int(fields[1]), current)
        elif kind == "gauge":
            current = {}
            gauges.append((fields[0], fields[1], current))
        elif kind == "f":
            current[tuple(map(int, fields[:6]))] = scalar(fields[6:])
        elif kind == "g":
            current[tuple(map(int, fields[:3]))] = scalar(fields[3:])
        elif kind == "lattice":
            lattices[fields[0]] = list(map(int, fields[1:]))
        elif kind == "word":
            current = []
            words.append((list(map(int, fields)), current))
        elif kind == "count":
            assert int(fields[0]) == len(current)
            current.append(int(fields[1]))
        elif kind == "end":
            return systems, gauges, lattices, words
        else:
            raise ValueError(f"unknown record {kind}")
    raise ValueError("the table is truncated")


def main():
    systems, gauges, lattices, words = read(sys.stdin)
    rules = {rank: Rules(rank) for rank in (3, 6)}
    expected = {3: (136, 12), 6: (2176, 36)}
    assert len(systems) == 16 and len(gauges) == 8 and len(lattices) == 4 and len(words) == 9

    equations = 0
    for name, (rank, table) in systems.items():
        ring = rules[rank]
        assert set(table) == set(ring.moves()), f"{name} has the wrong coordinates"
        total, failures = ring.pentagons(table)
        equations += total
        want = expected[rank][1] if name.endswith("corrupt") else 0
        assert (total, failures) == (expected[rank][0], want), (name, total, failures)
        if not name.endswith(("corrupt", "moved")):
            sign = 1 if "-plus" in name else -1
            for move, value in table.items():
                assert value == ring.printed(move, sign), (name, move)
        print(f"{name:22} {total} pentagons, {failures} failures")

    for source, target, gauge in gauges:
        rank, before = systems[source]
        _, after = systems[target]
        assert set(gauge) == rules[rank].vertices
        assert all(value != ZERO for value in gauge.values())
        assert before != after
        # Clear denominators to avoid relying on division in either program.
        for (a, b, c, d, e, f), value in before.items():
            source_side = times(times(gauge[a, b, e], gauge[e, c, d]), value)
            target_side = times(times(gauge[b, c, f], gauge[a, f, d]), after[a, b, c, d, e, f])
            assert source_side == target_side, (source, target)

    for name, (rank, *torsion) in lattices.items():
        ring = rules[systems[name][0]]
        # A pivot of degree g loses rank exactly modulo the primes dividing g.
        for prime in (2, 3, 5, 1_000_003):
            assert ring.lattice_rank(prime) == rank - sum(g % prime == 0 for g in torsion)

    for word, counts in words:
        assert counts == rules[6].count(word), word

    # The classes are the roots of 2 m^2 = 1, one for each square root of two.
    for prime in (2, 3, 5, 7, 11, 17, 23):
        roots = [m for m in range(prime) if 2 * m * m % prime == 1]
        assert ising_classes(prime) == roots, prime

    print(
        f"checked {equations} pentagons, {len(gauges)} gauge witnesses, "
        f"{len(lattices)} gauge lattices, {len(words)} words "
        "and the Ising classes over seven prime fields"
    )


if __name__ == "__main__":
    main()
