"""Test the quartic atlas checker with an independent oracle and with mutations.

Run with python3 tests/quartic_check.py CHECKER [PRODUCER] [--degree N] [--seed S].
CHECKER is the built quartic-check program. PRODUCER is the built quartic
example. Without a producer only the oracle and the mutations of its rows run.

The oracle constructs its own atlases from the definitions. It sweeps out the
orbits of all matchings, lists every symmetry of a representative and solves
the Bianchi equations over the rationals. A character computation with power
sums predicts the total dimension at larger degree. The oracle uses none of
the algorithms of the checker or the producer.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from pathlib import Path
import random
import subprocess
import tempfile

PERMUTATIONS = tuple(permutations(range(4)))
# The split with number a puts slot 0 with slot a + 1.
SPLIT = {frozenset(pair): a for a in range(3)
         for pair in [(0, a + 1), tuple({1, 2, 3} - {a + 1})]}


# The oracle


def matchings(slots):
    """List all perfect matchings as sets of pairs."""
    if not slots:
        yield ()
        return
    first, rest = slots[0], slots[1:]
    for i, other in enumerate(rest):
        for tail in matchings(rest[:i] + rest[i + 1:]):
            yield ((first, other), *tail)


def mates(pairs, size):
    result = [0] * size
    for a, b in pairs:
        result[a], result[b] = b, a
    return tuple(result)


def slot_moves(n):
    """Generate all relabellings by exchanging adjacent slots or vertices."""
    for a in range(4 * n - 1):
        if a % 4 != 3:
            move = list(range(4 * n))
            move[a], move[a + 1] = a + 1, a
            yield move
    for v in range(n - 1):
        move = list(range(4 * n))
        for i in range(4):
            move[4 * v + i], move[4 * v + 4 + i] = 4 * v + 4 + i, 4 * v + i
        yield move


def orbits(n):
    """Sweep out the orbits of all matchings. Return representatives and sizes."""
    moves = list(slot_moves(n))
    unseen = {mates(m, 4 * n) for m in matchings(tuple(range(4 * n)))}
    while unseen:
        root = unseen.pop()
        stack, size = [root], 1
        while stack:
            mate = stack.pop()
            for move in moves:
                image = [0] * len(mate)
                for s, t in enumerate(mate):
                    image[move[s]] = move[t]
                image = tuple(image)
                if image in unseen:
                    unseen.remove(image)
                    stack.append(image)
                    size += 1
        yield root, size


def symmetries(mate, n):
    """List every symmetry by assigning whole vertices and checking each edge."""
    move = [None] * (4 * n)

    def extend(v, free):
        if v == n:
            yield tuple(move)
            return
        for w in free:
            for inside in PERMUTATIONS:
                for i in range(4):
                    move[4 * v + i] = 4 * w + inside[i]
                if all(mate[s] >= 4 * v + 4 or mate[move[s]] == move[mate[s]]
                       for s in range(4 * v, 4 * v + 4)):
                    yield from extend(v + 1, free - {w})

    yield from extend(0, frozenset(range(n)))


def rank(rows):
    """Rank over the rationals. Each row is a dictionary of nonzero entries."""
    pivots = {}
    for row in rows:
        row = {i: Fraction(c) for i, c in row.items() if c}
        while row:
            lead = min(row)
            if lead not in pivots:
                scale = row[lead]
                pivots[lead] = {i: c / scale for i, c in row.items()}
                break
            scale = row[lead]
            for i, c in pivots[lead].items():
                row[i] = row.get(i, 0) - scale * c
                if not row[i]:
                    del row[i]
    return len(pivots)


def dimension(group, n):
    """Dimension of the functions of n splits fixed by the group with zero vertex sums."""
    actions = set()
    for move in group:
        actions.add(tuple((move[4 * v] // 4, tuple(
            SPLIT[frozenset((move[4 * v] % 4, move[4 * v + a + 1] % 4))] for a in range(3)))
            for v in range(n)))
    label = {}
    for x in product(range(3), repeat=n):
        if x in label:
            continue
        # The listed symmetries form a group, so one sweep gives the whole orbit.
        number = len(set(label.values()))
        for action in actions:
            y = [0] * n
            for v, (w, turn) in enumerate(action):
                y[w] = turn[x[v]]
            label[tuple(y)] = number
    equations = []
    for v in range(n):
        for x in product(range(3), repeat=n):
            if x[v] == 0:
                equations.append(Counter(label[(*x[:v], a, *x[v + 1:])] for a in range(3)))
    return len(set(label.values())) - rank(equations)


def triangle(mate, n):
    count = Counter()
    for s, t in enumerate(mate):
        if s < t:
            count[s // 4, t // 4] += 1
    return [count[v, w] for v in range(n) for w in range(v, n)]


def atlas(n):
    """Rows built from the definitions alone."""
    total = 24 ** n * factorial(n)
    rows = []
    for mate, size in orbits(n):
        group = list(symmetries(mate, n))
        assert len(group) * size == total
        rows.append([n, *triangle(mate, n), len(group), dimension(group, n)])
    return rows


def recomputed(row):
    """The numbers of a row, computed from the definitions for one wiring of its edges."""
    n = row[0]
    pairs = [(v, w) for v in range(n) for w in range(v, n)]
    free = [iter(range(4 * v, 4 * v + 4)) for v in range(n)]
    edges = [(next(free[v]), next(free[w])) for (v, w), k in zip(pairs, row[1:]) for _ in range(k)]
    group = list(symmetries(mates(edges, 4 * n), n))
    return [*row[:-2], len(group), dimension(group, n)]


def predicted(maximum):
    """Total dimensions from the character of the two by two Young diagram.

    The generating function of the symmetric powers of this character obeys
    n H_n = sum_k P_k H_{n-k} in power sums. A permutation fixes a matching by
    exchanging pairs of equal cycles or by turning an even cycle half way.
    """
    character = [((1, 1, 1, 1), Fraction(1, 12)), ((2, 2), Fraction(1, 4)),
                 ((1, 3), Fraction(-1, 3))]

    def fixed(cycles):
        value = 1
        for k, m in Counter(cycles).items():
            value *= sum(factorial(m) // (factorial(m - 2 * j) * factorial(j) * 2 ** j) * k ** j
                         for j in range(m // 2 + 1) if k % 2 == 0 or m == 2 * j)
        return value

    powers = [{(): Fraction(1)}]
    yield 1
    for n in range(1, maximum + 1):
        total = Counter()
        for k in range(1, n + 1):
            for cycles, c in powers[n - k].items():
                for part, d in character:
                    total[tuple(sorted((*cycles, *(k * i for i in part))))] += c * d / n
        powers.append(total)
        value = sum(c * fixed(cycles) for cycles, c in total.items())
        assert value.denominator == 1
        yield int(value)


# The checker


def text(rows):
    return "".join(" ".join(map(str, row)) + "\n" for row in rows).encode()


def relabel(row, rng):
    """Apply a random permutation to the vertices of a row."""
    n = row[0]
    pairs = [(v, w) for v in range(n) for w in range(v, n)]
    order = rng.sample(range(n), n)
    entries = {(min(order[v], order[w]), max(order[v], order[w])): k
               for (v, w), k in zip(pairs, row[1:])}
    return [n, *(entries[p] for p in pairs), *row[-2:]]


def canonical(row):
    """The largest matrix over all vertex orders, with the row's numbers."""
    n = row[0]
    pairs = [(v, w) for v in range(n) for w in range(v, n)]
    entry = dict(zip(pairs, row[1:]))
    return max(tuple(entry[min(p[v], p[w]), max(p[v], p[w])] for v, w in pairs)
               for p in permutations(range(n))) + tuple(row[-2:])


class Checker:
    def __init__(self, program, directory):
        self.program = program
        self.path = Path(directory) / "rows"
        self.rejected = 0
        self.cases = []

    def accept(self, n, data, rows, total):
        self.path.write_bytes(data)
        result = subprocess.run([self.program, str(n), self.path], capture_output=True)
        count = factorial(4 * n) // (factorial(2 * n) * 4 ** n)
        expected = (f"verified degree {n}: {rows} diagrams, {count} matchings, "
                    f"curvature dimension {total}\n")
        if result.returncode or result.stdout.decode() != expected:
            raise RuntimeError(f"degree {n}: {result.stdout!r} {result.stderr!r}")

    def reject(self, n, data, reason):
        self.cases.append((n, data, reason))

    def flush(self):
        """Run the collected cases, three at a time, on standard input."""
        def run(case):
            n, data, reason = case
            result = subprocess.run([self.program, str(n)], input=data, capture_output=True)
            if result.returncode != 1 or result.stdout or reason not in result.stderr.decode():
                raise RuntimeError(f"degree {n}, expected {reason!r}: {result.stdout!r} "
                                   f"{result.stderr!r} for {data[:300]!r}")

        with ThreadPoolExecutor(3) as pool:
            for _ in pool.map(run, self.cases):
                self.rejected += 1
        self.cases = []


def mutate(checker, rows, rng, samples):
    """Damage a correct atlas. Every case names the reason for its rejection."""
    n = rows[0][0]
    width = n * (n + 1) // 2

    def change(line, column, value):
        copy = [list(row) for row in rows]
        copy[line][column] = value
        return text(copy)

    for line in rng.sample(range(len(rows)), min(samples, len(rows))):
        bad = f"line {line + 1}: row rejected"
        order, dim = rows[line][-2:]
        for value in {2 * order, order // 2, order + 1, 0, order + 2 ** 64, 10 ** 400}:
            checker.reject(n, change(line, -2, value), bad)
        for value in {dim + 1, max(dim - 1, 0) if dim else 2, dim + 2 ** 64}:
            checker.reject(n, change(line, -1, value), bad)
        for value in (n + 1, n - 1):
            checker.reject(n, change(line, 0, value), bad)
        column = 1 + rng.randrange(width)
        for value in (rows[line][column] + 1, 10 ** 30):
            checker.reject(n, change(line, column, value), bad)
        # Dropping or repeating a row breaks the total.
        checker.reject(n, text(rows[:line] + rows[line + 1:]), "orbit sizes add to")
        copy = relabel(rows[line], rng)
        checker.reject(n, text([*rows, copy]), "orbit sizes add to")
        # Repeating a row in place of another one with an orbit of the same size does not.
        same = [i for i, row in enumerate(rows) if i != line and row[-2] == order]
        if same:
            i = rng.choice(same)
            checker.reject(n, text(rows[:i] + [copy] + rows[i + 1:]), "same fingerprint")
        # Exchange the numbers of two rows.
        other = [i for i, row in enumerate(rows) if row[-2:] != rows[line][-2:]]
        if other:
            swapped = [list(row) for row in rows]
            i = rng.choice(other)
            swapped[line][-2:], swapped[i][-2:] = rows[i][-2:], rows[line][-2:]
            checker.reject(n, text(swapped), f"line {min(i, line) + 1}: row rejected")
    checker.reject(n, b"", "orbit sizes add to 0")


def malformed(checker, rows):
    n = rows[0][0]
    good = text(rows).splitlines()
    line = len(good) // 2
    row = good[line]
    fields = row.split(b" ")
    cases = [b"", b" ", b" " + row, row + b" ", row.replace(b" ", b"  ", 1),
             row.replace(b" ", b"\t", 1), row + b"\r", row + b"\0", b"+" + row, b"-" + row,
             b"0x" + row, row + b" 1", b" ".join(fields[:-1]), b" ".join(fields[1:]),
             row + b".0", row + b"e0", row.replace(b" ", b",", 1), row + b" # comment",
             row + "\u0661".encode()]
    for bad in cases:
        data = b"\n".join([*good[:line], bad, *good[line + 1:]]) + b"\n"
        checker.reject(n, data, f"line {line + 1}: expected {n * (n + 1) // 2 + 3} decimal fields")
    checker.reject(n, b"\n".join(good) + b"\n\n", f"line {len(good) + 1}: expected")
    checker.reject(n + 1, text(rows), "line 1: expected")
    for arguments in ([], ["x"], ["-1"], ["1", "/nonexistent/rows"], ["1", "a", "b"]):
        result = subprocess.run([checker.program, *arguments], capture_output=True,
                                stdin=subprocess.DEVNULL)
        if result.returncode != 1 or result.stdout or not result.stderr:
            raise RuntimeError(f"arguments {arguments}: {result!r}")
        checker.rejected += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("checker")
    parser.add_argument("producer", nargs="?")
    parser.add_argument("--degree", type=int, default=7, help="largest exported degree")
    parser.add_argument("--seed", type=int, default=20261229)
    options = parser.parse_args()
    rng = random.Random(options.seed)
    totals = list(predicted(max(options.degree, 4)))
    with tempfile.TemporaryDirectory() as directory:
        checker = Checker(options.checker, directory)
        checker.accept(0, b"0 1 1\n", 1, 1)
        for n in range(1, 4):
            rows = atlas(n)
            assert sum(row[-1] for row in rows) == totals[n]
            checker.accept(n, text(rows), len(rows), totals[n])
            mutate(checker, rows, rng, 4)
            malformed(checker, rows)
            checker.flush()
            print(f"degree {n}: {len(rows)} diagrams and dimension {totals[n]} "
                  "agree with the definitions", flush=True)
            if options.producer:
                export = subprocess.check_output([options.producer, "export", str(n)])
                exported = [list(map(int, line.split())) for line in export.splitlines()]
                if sorted(map(canonical, exported)) != sorted(map(canonical, rows)):
                    raise RuntimeError(f"the exported rows of degree {n} differ from the oracle")
        for n in range(4, options.degree + 1) if options.producer else []:
            export = subprocess.check_output([options.producer, "export", str(n)])
            rows = [list(map(int, line.split())) for line in export.splitlines()]
            checker.accept(n, export, len(rows), totals[n])
            if n == 4 and rows != list(map(recomputed, rows)):
                raise RuntimeError("the exported numbers of degree 4 differ from the definitions")
            # The order of rows and vertices must not matter. Nor must the last newline.
            shuffled = [relabel(row, rng) for row in rng.sample(rows, len(rows))]
            checker.accept(n, text(shuffled)[:-1], len(rows), totals[n])
            if n <= 7:
                mutate(checker, rows, rng, 6)
                malformed(checker, rows)
                checker.flush()
            print(f"degree {n}: accepted {len(rows)} exported diagrams, dimension {totals[n]} "
                  "agrees with the character", flush=True)
        print(f"rejected {checker.rejected} damaged inputs")


if __name__ == "__main__":
    main()
