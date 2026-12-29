"""Test the compact basis checker with an independent oracle and with mutations.

Run with python3 tests/quartic_compact.py CHECKER PRODUCER [--degree N] [--seed S].
CHECKER is the built quartic-compact program and PRODUCER the built quartic
example.

The oracle knows only what a curvature tensor satisfies. It writes down
R_bacd = -R_abcd, R_cdab = R_abcd, R_abcd + R_acdb + R_adbc = 0 and the exchange
of factors for every complete contraction of up to three tensors, and solves
these equations over the rationals. An exported element is expanded from its
definition into contractions of its diagram. No frequency action, symmetry
group or orbit label enters.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import product
import random
import re
import subprocess

COUNTS = [(1, 1), (1, 1), (3, 3), (7, 8), (20, 26), (56, 90), (187, 409), (654, 2246),
          (2705, 16396), (12587, 150728), (67902, 1677445)]


# The space of contractions


def matchings(slots):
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


def moved(mate, move):
    image = [0] * len(mate)
    for s, t in enumerate(mate):
        image[move[s]] = move[t]
    return tuple(image)


def at(n, v, places):
    """Send the slot in place i of tensor v to places[i]."""
    move = list(range(4 * n))
    for i, j in enumerate(places):
        move[4 * v + i] = 4 * v + j
    return move


CYCLE = (0, 3, 1, 2)  # a b c d is read as a c d b
TWICE = (0, 2, 3, 1)  # a b c d is read as a d b c


class Space:
    """Rational combinations of matchings modulo the curvature relations."""

    def __init__(self, n):
        self.n = n
        signed = [(at(n, v, (1, 0, 2, 3)), -1) for v in range(n)]
        signed += [(at(n, v, (2, 3, 0, 1)), 1) for v in range(n)]
        for v in range(n - 1):
            move = list(range(4 * n))
            for i in range(4):
                move[4 * v + i], move[4 * v + 4 + i] = 4 * v + 4 + i, 4 * v + i
            signed.append((move, 1))
        # Relations between two contractions identify them up to a sign.
        self.label = {}
        zero = set()
        classes = 0
        nodes = [mates(m, 4 * n) for m in matchings(tuple(range(4 * n)))]
        for root in nodes:
            if root in self.label:
                continue
            self.label[root] = (classes, 1)
            stack = [root]
            while stack:
                mate = stack.pop()
                sign = self.label[mate][1]
                for move, change in signed:
                    image = moved(mate, move)
                    if image not in self.label:
                        self.label[image] = (classes, sign * change)
                        stack.append(image)
                    elif self.label[image][1] != sign * change:
                        zero.add(classes)
            classes += 1
        # The Bianchi identity at every position of every contraction.
        rows = {((k, 1),) for k in zero}
        for mate in nodes:
            for v in range(n):
                row = Counter()
                for places in (range(4), CYCLE, TWICE):
                    k, sign = self.label[moved(mate, at(n, v, places))]
                    row[k] += sign
                rows.add(tuple(sorted((k, c) for k, c in row.items() if c)))
        self.pivots = {}
        for row in rows:
            self.add(dict(row))
        self.dimension = classes - len(self.pivots)

    def remainder(self, row):
        """Subtract relations until no pivot is left."""
        row = {i: Fraction(c) for i, c in row.items() if c}
        rest = {}
        while row:
            lead = min(row)
            c = row.pop(lead)
            if lead not in self.pivots:
                rest[lead] = c
                continue
            for i, d in self.pivots[lead].items():
                if i != lead:
                    row[i] = row.get(i, 0) - c * d
                    if not row[i]:
                        del row[i]
        return rest

    def add(self, row):
        """Impose one more equation. Return whether it is new."""
        row = self.remainder(row)
        if not row:
            return False
        lead = min(row)
        self.pivots[lead] = {i: c / row[lead] for i, c in row.items()}
        return True

    def vector(self, combination):
        """Classes of a combination of (coefficient, matching) terms."""
        total = Counter()
        for c, mate in combination:
            k, sign = self.label[mate]
            total[k] += c * sign
        return total


# Elements from their definition


def times(x, y):
    (a, b), (c, d) = x, y
    return (a * c - b * d, a * d + b * c - b * d)


OMEGA = [(1, 0), (0, 1), (-1, -1)]


def wired(n, triangle):
    """Assign free slots to the edges in the order of the triangle."""
    pairs = [(v, w) for v in range(n) for w in range(v, n)]
    free = [iter(range(4 * v, 4 * v + 4)) for v in range(n)]
    return mates([(next(free[v]), next(free[w]))
                  for (v, w), k in zip(pairs, triangle) for _ in range(k)], 4 * n)


def expanded(n, mate, element):
    """The trace of (a + b w) E_root over all choices of slot orders."""
    root, a, b, half = element
    for x in product(range(3), repeat=n):
        power = sum(-k if root >> v & 1 else k for v, k in enumerate(x))
        p, q = times((a, b), OMEGA[-power % 3])
        move = [s for v, k in enumerate(x) for s in at(n, v, (range(4), CYCLE, TWICE)[k])[4 * v:4 * v + 4]]
        yield Fraction(2 * p - q, 3 ** n * (1 + half)), moved(mate, move)


def rows(data):
    """Split an export into triangles, orders and elements."""
    for line in data.decode().splitlines():
        xs = [int(x) for x in line.split()]
        n = xs[0]
        k = n * (n + 1) // 2 + 1
        rest = xs[k + 2:]
        yield n, xs[1:k], xs[k], [tuple(rest[i:i + 4]) for i in range(0, len(rest), 4)]


def oracle(producer, n, rng):
    """The exported elements are a basis, and Rust reductions are identities."""
    space = Space(n)
    data = list(rows(subprocess.check_output([producer, "basis", str(n)])))
    assert sum(len(ds) for *_, ds in data) == space.dimension == COUNTS[n][1]
    vectors = {}
    for _, triangle, _, ds in data:
        mate = wired(n, triangle)
        for d in ds:
            vectors[mate, d] = space.vector(expanded(n, mate, d))
    # Reduce contractions and compare with the literal space.
    nodes = list(space.label)
    for word in rng.sample(nodes, min(60, len(nodes))):
        text = subprocess.check_output([producer, "reduce", *map(str, word)]).decode()
        head = tuple(map(int, re.search(r"mates \[(.*?)\]", text)[1].split(",")))
        difference = Counter(space.vector([(1, word)]))
        for value, root, a, b, half, denominator, terms in re.findall(
                r"^(-?\d+) \* \((\d+), (-?\d+), (-?\d+), (\w+)\) = .*denominator: (\d+), "
                r"terms: \[(.*)\] \}$", text, re.M):
            d = (int(root), int(a), int(b), int(half == "true"))
            for k, c in vectors[head, d].items():
                difference[k] -= int(value) * c
            # The printed binary expansion is the same class.
            binary = [(Fraction(int(c), int(denominator)), moved(head, [
                s for v in range(n)
                for s in at(n, v, CYCLE if int(x) >> v & 1 else range(4))[4 * v:4 * v + 4]]))
                for x, c in re.findall(r"\((\d+), (-?\d+)\)", terms)]
            gap = Counter(vectors[head, d])
            for k, c in space.vector(binary).items():
                gap[k] -= c
            assert not space.remainder(gap), (word, d)
        assert not space.remainder(difference), word
    # Adding all elements to the relations removes one dimension each time.
    for key, vector in vectors.items():
        assert space.add(vector), key
    print(f"oracle: degree {n} has {space.dimension} independent elements", flush=True)


# The checker


def line(n, triangle, order, ds, dim=None):
    fields = [n, *triangle, order, len(ds) if dim is None else dim, *(x for d in ds for x in d)]
    return " ".join(map(str, fields))


def damaged(n, row, rng):
    """Change one row. Yield the text and the reason for its rejection."""
    _, triangle, order, ds = row
    invalid = "invalid basis row"
    for m in (0, order + 1, 2 * order, order + 2 ** 64):
        yield line(n, triangle, m, ds), invalid
    i = rng.randrange(len(triangle))
    yield line(n, [t + (i == j) for j, t in enumerate(triangle)], order, ds), invalid
    yield line(n + 1, triangle, order, ds), invalid
    yield line(n, triangle, order, [*ds, (0, 1, 0, 0)]), invalid
    if not ds:
        return
    i = rng.randrange(len(ds))
    root, a, b, half = ds[i]
    for new in [(root + 1, a, b, half), (root + 2 ** n, a, b, half), (root, a + 1, b, half),
                (root, a, b - 1, half), (root, -a, -b, half), (root, 2 * a, 2 * b, half),
                (root, a, b, 1 - half), ((1 << n) - 1 - root, a, b, half),
                (root, a + 2 ** 64, b, half)]:
        yield line(n, triangle, order, [*ds[:i], new, *ds[i + 1:]]), invalid
    yield line(n, triangle, order, [*ds[:i], *ds[i + 1:]]), invalid
    yield line(n, triangle, order, [*ds, ds[i]]), invalid
    if len(ds) > 1:
        j = rng.choice([j for j in range(len(ds)) if j != i])
        swapped = list(ds)
        swapped[i], swapped[j] = ds[j], ds[i]
        yield line(n, triangle, order, swapped), invalid
        yield line(n, triangle, order, [*ds[:i], ds[j], *ds[i + 1:]]), invalid
    malformed = "malformed basis row"
    yield line(n, triangle, order, ds, len(ds) + 1), malformed
    yield line(n, triangle, order, ds, len(ds) - 1), malformed
    yield line(n, triangle, order, [*ds[:i], (-1, a, b, half), *ds[i + 1:]]), malformed
    yield line(n, triangle, order, [*ds[:i], (root, a, b, 2), *ds[i + 1:]]), malformed


def malformed(text):
    fields = text.split(" ")
    return ["", " ", " " + text, text + " ", text.replace(" ", "  ", 1), text.replace(" ", "\t", 1),
            text + "\r", "+" + text, "--" + text, "-" + text, text + " -", text + "-", text + " 0",
            text + " x", " ".join(fields[1:]), " ".join(fields[:-1]), text + ".0", text + "\u0661"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checker")
    parser.add_argument("producer")
    parser.add_argument("--degree", type=int, default=7)
    parser.add_argument("--seed", type=int, default=20261229)
    options = parser.parse_args()
    rng = random.Random(options.seed)

    def run(n, lines):
        data = "".join(text + "\n" for text in lines).encode()
        return subprocess.run([options.checker, str(n)], input=data, capture_output=True)

    def accept(n, lines):
        result = run(n, lines)
        message = "verified degree {}: {} diagrams, {} basis elements\n".format(n, *COUNTS[n])
        if result.returncode or result.stdout.decode() != message:
            raise RuntimeError(f"degree {n}: {result.stdout!r} {result.stderr!r}")

    for n in range(1, 4):
        oracle(options.producer, n, rng)
    cases = []
    for n in range(options.degree + 1):
        data = subprocess.check_output([options.producer, "basis", str(n)])
        lines = data.decode().splitlines()
        accept(n, lines)
        # The order of the rows does not matter.
        accept(n, rng.sample(lines, len(lines)))
        print(f"accepted degree {n}: {COUNTS[n][0]} diagrams, {COUNTS[n][1]} elements", flush=True)
        if not 1 <= n <= 6:
            continue
        table = list(rows(data))
        for i in rng.sample(range(len(table)), min(8, len(table))):
            for text, reason in damaged(n, table[i], rng):
                cases.append((n, [*lines[:i], text, *lines[i + 1:]], f"{reason} {i + 1}\n"))
            cases.append((n, lines[:i] + lines[i + 1:], "orbit sizes add to"))
            cases.append((n, [*lines, lines[i]], "orbit sizes add to"))
            # Exchange the elements of two diagrams with the same dimension.
            _, triangle, order, ds = table[i]
            other = [row for row in table if len(row[3]) == len(ds) and row[3] != ds]
            if other:
                text = line(n, triangle, order, rng.choice(other)[3])
                cases.append((n, [*lines[:i], text, *lines[i + 1:]], f"invalid basis row {i + 1}\n"))
        i = len(lines) // 2
        for text in malformed(lines[i]):
            cases.append((n, [*lines[:i], text, *lines[i + 1:]], f"basis row {i + 1}\n"))
        # Two rows with orbits of the same size.
        for i, row in enumerate(table):
            j = next((j for j in range(i) if table[j][2] == row[2]), None)
            if j is not None:
                cases.append((n, [*lines[:i], lines[j], *lines[i + 1:]], "same fingerprint"))
                break
    cases.append((13, [], "degree exceeds 12"))

    def reject(case):
        n, lines, reason = case
        result = run(n, lines)
        if result.returncode != 1 or result.stdout or reason not in result.stderr.decode():
            raise RuntimeError(f"degree {n}, expected {reason!r}: {result.stdout!r} {result.stderr!r}")

    with ThreadPoolExecutor(3) as pool:
        rejected = len(list(pool.map(reject, cases)))
    print(f"rejected {rejected} damaged files for the expected reason")


if __name__ == "__main__":
    main()
