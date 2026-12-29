#!/usr/bin/env python3
"""Independent checks of the tables printed by examples/fibonacci.rs.

Run with

    cargo run --locked --example fibonacci -- --tables | python3 tests/fibonacci_oracle.py

The fusion rules, pentagons, hexagons, modular data and path matrices are
rebuilt here from their definitions. Numbers are polynomials with Python
fractions modulo a minimal polynomial over Q, so no width limit applies. The
Jones polynomials come from Temperley-Lieb diagrams over the integers. Nothing
is imported from the Rust crate.
"""

import itertools
import sys
from collections import Counter
from fractions import Fraction

LABELS = (0, 1)


class Field:
    """Q[x] modulo x^4 + c3 x^3 + c2 x^2 + c1 x + c0."""

    def __init__(self, tail):
        self.tail = [Fraction(x) for x in tail]
        self.zero = (Fraction(0),) * 4
        self.one = self.number(1)
        self.x = tuple(map(Fraction, (0, 1, 0, 0)))

    def number(self, value):
        return (Fraction(value), Fraction(0), Fraction(0), Fraction(0))

    def add(self, *terms):
        return tuple(map(sum, zip(self.zero, *terms)))

    def scale(self, c, x):
        return tuple(c * y for y in x)

    def sub(self, x, y):
        return self.add(x, self.scale(-1, y))

    def mul(self, *factors):
        total = self.one
        for y in factors:
            wide = [Fraction(0)] * 7
            for i, j in itertools.product(range(4), repeat=2):
                wide[i + j] += total[i] * y[j]
            for top in (6, 5, 4):
                for i, c in enumerate(self.tail):
                    wide[top - 4 + i] -= wide[top] * c
            total = tuple(wide[:4])
        return total

    def inverse(self, x):
        """Solves x y = 1 by elimination on the matrix of multiplication by x."""
        columns = [x]
        for _ in range(3):
            columns.append(self.mul(columns[-1], self.x))
        rows = [[c[i] for c in columns] + [self.one[i]] for i in range(4)]
        for i in range(4):
            pivot = next(r for r in range(i, 4) if rows[r][i])
            rows[i], rows[pivot] = rows[pivot], rows[i]
            rows[i] = [y / rows[i][i] for y in rows[i]]
            for r in range(4):
                if r != i:
                    rows[r] = [a - rows[r][i] * b for a, b in zip(rows[r], rows[i])]
        return tuple(row[4] for row in rows)

    def power(self, x, n):
        if n < 0:
            return self.power(self.inverse(x), -n)
        return self.mul(*[x] * n)


# The fifth root of unity, with phi = -z^2 - z^3.
CYCLOTOMIC = Field([1, 1, 1, 1])
# The positive root s of s^4 + s^2 = 1, with phi = 1 + s^2.
RADICAL = Field([-1, 0, 1, 0])
PHI = {
    CYCLOTOMIC: tuple(map(Fraction, (0, 0, -1, -1))),
    RADICAL: tuple(map(Fraction, (1, 0, 1, 0))),
}


def scalar(field, words):
    c0, c1, d0, d1 = map(Fraction, words)
    c, d = (field.add(field.number(a), field.scale(b, PHI[field])) for a, b in ((c0, c1), (d0, d1)))
    return field.add(c, field.mul(d, field.x))


def fuses(a, b, c):
    return a + b + c != 1


def channels(a, b):
    return [c for c in LABELS if fuses(a, b, c)]


VERTICES = [v for v in itertools.product(LABELS, repeat=3) if fuses(*v)]
MOVES = [
    (a, b, c, d, e, f)
    for a, b, c, d, e, f in itertools.product(LABELS, repeat=6)
    if fuses(a, b, e) and fuses(e, c, d) and fuses(b, c, f) and fuses(a, f, d)
]


def pentagons(field, table):
    """Returns the numbers of scalar equations and of failures."""
    total = failures = 0
    for a, b, c, d, e, f, g, h, t in itertools.product(LABELS, repeat=9):
        trees = [(a, b, e), (e, c, f), (f, d, t), (c, d, g), (b, g, h), (a, h, t)]
        if not all(fuses(*v) for v in trees):
            continue
        total += 1
        short = field.zero
        if (e, c, d, t, f, g) in table and (a, b, g, t, e, h) in table:
            short = field.mul(table[e, c, d, t, f, g], table[a, b, g, t, e, h])
        long = field.zero
        for j in LABELS:
            route = [(a, b, c, f, e, j), (a, j, d, t, f, h), (b, c, d, h, j, g)]
            if all(move in table for move in route):
                long = field.add(long, field.mul(*(table[move] for move in route)))
        failures += short != long
    return total, failures


def hexagons(field, table, crossing):
    """Move c past a and b separately, and past their product."""
    total = failures = 0
    for a, b, c, d, x, y in itertools.product(LABELS, repeat=6):
        if not (fuses(a, c, x) and fuses(x, b, d) and fuses(b, c, y) and fuses(a, y, d)):
            continue
        total += 1
        apart = field.mul(crossing[a, c, x], table[a, c, b, d, x, y], crossing[b, c, y])
        together = field.zero
        for f in channels(a, b):
            if fuses(f, c, d):
                term = field.mul(table[c, a, b, d, x, f], crossing[f, c, d], table[a, b, c, d, f, y])
                together = field.add(together, term)
        failures += apart != together
    return total, failures


def transform(field, table, gauge):
    return {
        (a, b, c, d, e, f): field.mul(
            table[a, b, c, d, e, f],
            gauge[a, b, e],
            gauge[e, c, d],
            field.inverse(field.mul(gauge[b, c, f], gauge[a, f, d])),
        )
        for a, b, c, d, e, f in MOVES
    }


def solutions(prime):
    """All invertible pentagon solutions over GF(p) with strict unit.

    Every symbol with a unit leg among a, b, c is one. The five symbols left
    have three tau legs. Returns the values of the gauge invariant.
    """
    fixed = {m: 1 for m in MOVES if 0 in m[:3]}
    free = [m for m in MOVES if 0 not in m[:3]]
    assert len(free) == 5
    equations = []
    for a, b, c, d, e, f, g, h, t in itertools.product(LABELS, repeat=9):
        trees = [(a, b, e), (e, c, f), (f, d, t), (c, d, g), (b, g, h), (a, h, t)]
        if all(fuses(*v) for v in trees):
            short = [[(e, c, d, t, f, g), (a, b, g, t, e, h)]]
            long = [[(a, b, c, f, e, j), (a, j, d, t, f, h), (b, c, d, h, j, g)] for j in LABELS]
            equations.append([[r for r in side if set(r) <= set(MOVES)] for side in (short, long)])
    assert len(equations) == 50
    # Check each equation as soon as its last free symbol has a value.
    ready = [[] for _ in range(len(free) + 1)]
    for sides in equations:
        used = [free.index(m) + 1 for side in sides for route in side for m in route if m in free]
        ready[max(used, default=0)].append(sides)
    table, invariants = dict(fixed), Counter()

    def value(side):
        total = 0
        for route in side:
            product = 1
            for move in route:
                product *= table[move]
            total += product
        return total % prime

    def extend(count):
        if any(value(short) != value(long) for short, long in ready[count]):
            return
        if count < len(free):
            for candidate in range(prime):
                table[free[count]] = candidate
                extend(count + 1)
            return
        a, b, c, d = (table[1, 1, 1, 1, i, j] for i, j in itertools.product(LABELS, repeat=2))
        if table[1, 1, 1, 0, 1, 1] and (a * d - b * c) % prime:
            invariants[a] += 1

    extend(0)
    return invariants


def paths(length, total):
    """Fusion paths of tau from the unit, in lexicographic order."""
    found = [(0,)]
    for _ in range(length):
        found = [p + (y,) for p in found for y in channels(p[-1], 1)]
    return sorted(p for p in found if p[-1] == total)


def path_matrix(field, table, crossing, length, total, i):
    """Applies F, the crossing and F^-1 to the label i of every path."""
    index = paths(length, total)
    result = []
    for p in index:
        x, y, w = p[i - 1 : i + 2]
        row = []
        for q in index:
            value = field.zero
            if p[:i] == q[:i] and p[i + 1 :] == q[i + 1 :]:
                inner = [f for f in LABELS if fuses(x, f, w)]
                outer = [e for e in LABELS if fuses(x, 1, e) and fuses(e, 1, w)]
                assert len(inner) == len(outer)
                block = [[table[x, 1, 1, w, e, f] for f in inner] for e in outer]
                if len(inner) == 1:
                    inverse = [[field.inverse(block[0][0])]]
                else:
                    (s, t), (u, v) = block
                    scale = field.inverse(field.sub(field.mul(s, v), field.mul(t, u)))
                    minus = field.scale(-1, scale)
                    inverse = [
                        [field.mul(v, scale), field.mul(t, minus)],
                        [field.mul(u, minus), field.mul(s, scale)],
                    ]
                left, right = outer.index(y), outer.index(q[i])
                value = field.add(
                    *(
                        field.mul(block[left][n], crossing[1, 1, f], inverse[n][right])
                        for n, f in enumerate(inner)
                    )
                )
            row.append(value)
        result.append(row)
    return result


def product(field, left, right):
    columns = list(zip(*right))
    return [
        [field.add(*(field.mul(x, y) for x, y in zip(row, column))) for column in columns]
        for row in left
    ]


def jones(strands, word):
    """The Jones polynomial from Temperley-Lieb diagrams.

    A diagram is a perfect matching of n points below and n points above. The
    state maps diagrams to Laurent polynomials in A. Returns exponents of
    t^(1/2) with integer coefficients. A positive crossing is A + A^-1 e, each
    loop is -A^2 - A^-2, the framing factor is (-A^3)^-writhe and t = A^-4.
    """

    def multiply(diagram, i):
        """Stacks a cup and cap at i, i + 1 on top. Returns loops as well."""
        pairs = dict(diagram)
        a, b = strands + i, strands + i + 1
        if pairs[a] == b:
            return diagram, 1
        x, y = pairs[a], pairs[b]
        pairs.update({x: y, y: x, a: b, b: a})
        return tuple(sorted(pairs.items())), 0

    def polynomial_product(x, y):
        out = Counter()
        for (i, a), (j, b) in itertools.product(x.items(), y.items()):
            out[i + j] += a * b
        return out

    loop = Counter({2: -1, -2: -1})
    start = {i: strands + i for i in range(strands)}
    start.update({v: k for k, v in start.items()})
    state = {tuple(sorted(start.items())): Counter({0: 1})}
    for crossing in word:
        sign = 1 if crossing > 0 else -1
        after = {}
        for diagram, value in state.items():
            turned, loops = multiply(diagram, abs(crossing) - 1)
            bent = polynomial_product(value, loop) if loops else value
            for target, poly, shift in ((diagram, value, sign), (turned, bent, -sign)):
                into = after.setdefault(target, Counter())
                for exponent, c in poly.items():
                    into[exponent + shift] += c
        state = after

    bracket = Counter()
    for diagram, value in state.items():
        pairs, seen, loops = dict(diagram), set(), 0
        for point in range(2 * strands):
            if point in seen:
                continue
            loops += 1
            while point not in seen:
                seen.add(point)
                other = pairs[point]
                seen.add(other)
                point = (other + strands) % (2 * strands)
        for _ in range(loops - 1):
            value = polynomial_product(value, loop)
        bracket.update(value)
    writhe = sum(1 if x > 0 else -1 for x in word)
    result = {}
    for exponent, c in bracket.items():
        if c:
            shifted = exponent - 3 * writhe
            assert shifted % 2 == 0
            # A negative integer exponent in Python would produce a float.
            result[-shifted // 2] = -c if writhe % 2 else c
    return result


def read(lines):
    data = {name: {} for name in ("system", "gauge", "braiding", "generator", "closure")}
    values = {name: {} for name in ("dimension", "twist", "link", "spin", "charge")}
    target = None
    ended = False

    def put(mapping, key, value):
        assert key not in mapping, f"duplicate entry {key}"
        mapping[key] = value
        return value

    for line in lines:
        assert not ended
        kind, *words = line.split()
        field = RADICAL if target is not None and target[1] == "unitary" else CYCLOTOMIC
        if kind == "system":
            name, = words
            target = put(data[kind], name, {}), name
        elif kind == "gauge":
            assert len(words) == 2
            target = put(data[kind], tuple(words), {}), words
        elif kind == "braiding":
            k, = map(int, words)
            target = put(data[kind], k, {}), words
        elif kind == "generator":
            k, total, index, size = map(int, words)
            assert size == len(paths(5, total))
            target = put(data[kind], (k, total, index), []), words
        elif kind == "closure":
            strands, *word = map(int, words)
            assert strands > 0 and all(0 < abs(i) < strands for i in word)
            target = put(data[kind], (strands, *word), {}), words
        elif kind in ("f", "g", "r"):
            size = {"f": 6, "g": 3, "r": 3}[kind]
            key = tuple(map(int, words[:size]))
            put(target[0], key, scalar(field, words[size:]))
        elif kind == "m":
            target[0].append([scalar(field, words[i : i + 4]) for i in range(0, len(words), 4)])
        elif kind == "jones":
            put(target[0], int(words[0]), scalar(field, words[1:]))
        elif kind in ("spin", "charge"):
            k, value = words
            put(values[kind], int(k), Fraction(value))
        elif kind in values:
            size = {"dimension": 2, "twist": 2, "link": 3}[kind]
            put(values[kind], tuple(map(int, words[:size])), scalar(CYCLOTOMIC, words[size:]))
        else:
            assert kind == "end" and not words, line
            ended = True
    assert ended, "truncated input"
    assert {k: len(v) for k, v in data.items()} == {
        "system": 11, "gauge": 4, "braiding": 4, "generator": 32, "closure": 19,
    }
    assert {k: len(v) for k, v in values.items()} == {
        "dimension": 8, "twist": 8, "link": 16, "spin": 4, "charge": 4,
    }
    return data, values


def check_systems(systems, gauges):
    q = CYCLOTOMIC
    assert len(systems) == 11
    corner = (1, 1, 1, 1, 1, 1)
    invariants = {}
    for name in ("fibonacci", "yang-lee"):
        table = systems[name]
        assert sorted(table) == MOVES and len(MOVES) == 15
        assert pentagons(q, table) == (50, 0)
        assert pentagons(q, systems[f"{name}-corrupt"]) == (50, 4)
        changed = {m for m in MOVES if table[m] != systems[f"{name}-corrupt"][m]}
        assert changed == {corner}
        assert systems[f"{name}-corrupt"][corner] == q.scale(-1, table[corner])
        moved = systems[f"{name}-moved"]
        assert pentagons(q, moved) == (50, 0) and moved != table
        for source, target in ((name, f"{name}-moved"), (f"{name}-moved", name)):
            gauge = gauges[source, target]
            assert sorted(gauge) == VERTICES
            assert transform(q, systems[source], gauge) == systems[target]
        for system in (table, moved):
            a = q.mul(system[1, 1, 1, 1, 0, 0], system[1, 0, 1, 0, 1, 1])
            assert q.add(q.mul(a, a), a) == q.one
            assert invariants.setdefault(name, a) == a
    a, b = invariants["fibonacci"], invariants["yang-lee"]
    assert a == q.sub(PHI[q], q.one) and b == q.scale(-1, PHI[q])

    # The unitary table is real, consistent and orthogonal.
    table, s = systems["unitary"], RADICAL
    assert pentagons(s, table) == (50, 0)
    for a, b, c, d in itertools.product(LABELS, repeat=4):
        rows = [e for e in LABELS if fuses(a, b, e) and fuses(e, c, d)]
        columns = [f for f in LABELS if fuses(b, c, f) and fuses(a, f, d)]
        for e, g in itertools.product(rows, repeat=2):
            inner = s.add(*(s.mul(table[a, b, c, d, e, f], table[a, b, c, d, g, f]) for f in columns))
            assert inner == (s.one if e == g else s.zero)


def matches_phase(turns, root, order, expected):
    """Test a phase in [0,1) without projecting onto the nearest root."""
    exponent = order * turns
    return (
        0 <= turns < 1 and exponent.denominator == 1
        and CYCLOTOMIC.power(root, exponent.numerator) == expected
    )


def check_braidings(data, values):
    q = CYCLOTOMIC
    classes = Counter()
    for k in range(1, 5):
        table, crossing = data["system"][f"braided-{k}"], data["braiding"][k]
        assert sorted(crossing) == VERTICES and pentagons(q, table) == (50, 0)
        assert crossing[1, 1, 1] == q.scale(-1, q.power(q.x, k))
        inverse = {(a, b, c): q.inverse(crossing[b, a, c]) for a, b, c in VERTICES}
        assert hexagons(q, table, crossing) == (15, 0) == hexagons(q, table, inverse)
        for vertex in ((1, 1, 0), (1, 1, 1)):
            wrong = {**crossing, vertex: q.scale(-1, crossing[vertex])}
            assert hexagons(q, table, wrong)[1] > 0
        species = "fibonacci" if k in (1, 4) else "yang-lee"
        assert table == data["system"][species]
        classes[species] += 1

        # Dimensions, twists and links from traces.
        a = q.mul(table[1, 1, 1, 1, 0, 0], table[1, 0, 1, 0, 1, 1])
        d = [q.one, q.inverse(a)]
        twists = []
        for x in LABELS:
            trace = q.add(*(q.mul(d[c], crossing[x, x, c]) for c in channels(x, x)))
            twists.append(q.mul(trace, q.inverse(d[x])))
        links = [
            [
                q.add(*(q.mul(d[c], crossing[x, y, c], crossing[y, x, c]) for c in channels(x, y)))
                for y in LABELS
            ]
            for x in LABELS
        ]
        for x in LABELS:
            assert values["dimension"][k, x] == d[x] and values["twist"][k, x] == twists[x]
            for y in LABELS:
                assert values["link"][k, x, y] == links[x][y]

        # S^2 = D^2 and (S T)^3 = p S^2 with p = sum of d^2 theta.
        size = q.add(*(q.mul(x, x) for x in d))
        square = product(q, links, links)
        assert square == [[size, q.zero], [q.zero, size]] and size != q.zero
        turned = [[q.mul(links[x][y], twists[y]) for y in LABELS] for x in LABELS]
        cube = product(q, product(q, turned, turned), turned)
        gauss = q.add(*(q.mul(x, x, t) for x, t in zip(d, twists)))
        assert cube == [[q.mul(gauss, x) for x in row] for row in square]

        # exp(2 pi i h) is the twist. The ratio of Gauss sums is exp(2 pi i c / 4).
        spin, charge = values["spin"][k], values["charge"][k]
        zeta, reverse = q.x, q.add(*(q.mul(x, x, q.inverse(t)) for x, t in zip(d, twists)))
        assert matches_phase(spin, zeta, 5, twists[1])
        tenth = q.scale(-1, q.power(zeta, 3))
        ratio = q.mul(gauss, q.inverse(reverse))
        assert matches_phase(charge / 4, tenth, 10, ratio)
        # Truncating the exponent used to accept both of these mutations.
        assert not matches_phase(spin + Fraction(1, 100), zeta, 5, twists[1])
        assert not matches_phase((charge + Fraction(1, 5)) / 4, tenth, 10, ratio)
    assert classes == {"fibonacci": 2, "yang-lee": 2}


def check_paths(data):
    q = CYCLOTOMIC
    for k, total in itertools.product(range(1, 5), LABELS):
        table, crossing = data["system"][f"braided-{k}"], data["braiding"][k]
        size = len(paths(5, total))
        assert size == (3, 5)[total]
        identity = [[q.one if i == j else q.zero for j in range(size)] for i in range(size)]
        s = {}
        for i in range(1, 5):
            s[i] = data["generator"][k, total, i]
            assert s[i] == path_matrix(q, table, crossing, 5, total, i)
            # The two eigenvalues are the crossing symbols.
            shifted = [
                [[q.sub(x, q.mul(e, y)) for x, y in zip(*rows)] for rows in zip(s[i], identity)]
                for e in (crossing[1, 1, 0], crossing[1, 1, 1])
            ]
            assert product(q, *shifted) == [[q.zero] * size] * size
        for i, j in itertools.combinations(range(1, 5), 2):
            left, right = product(q, s[i], s[j]), product(q, s[j], s[i])
            if j == i + 1:
                assert left != right
                left, right = product(q, left, s[i]), product(q, right, s[j])
            assert left == right


def check_links(closures):
    q = CYCLOTOMIC
    known = {
        (1,): {0: 1},
        (2, 1, 1): {1: -1, 5: -1},
        (2, 1, 1, 1): {2: 1, 6: 1, 8: -1},
        (3, 1, -2, 1, -2): {4: 1, 2: -1, 0: 1, -2: -1, -4: 1},
        (3, 1, 1, 1, 2, 1, 1, 1, 2): {6: 1, 10: 1, 16: -1},
    }
    for (strands, *word), printed in closures.items():
        polynomial = jones(strands, word)
        assert all(isinstance(c, int) for c in polynomial.values())
        assert known.get((strands, *word), polynomial) == polynomial
        assert sorted(printed) == [1, 2, 3, 4]
        for k, value in printed.items():
            # t = zeta^k with the square root zeta^(3k).
            terms = (q.scale(c, q.power(q.x, 3 * k * e % 5)) for e, c in polynomial.items())
            assert q.add(*terms) == value, (strands, word, k)
    assert known.keys() <= closures.keys()
    return len(closures)


def main():
    data, values = read(sys.stdin)
    check_systems(data["system"], data["gauge"])
    check_braidings(data, values)
    check_paths(data)
    links = check_links(data["closure"])

    # The invariant takes one value for each root of a^2 + a = 1, and the free
    # gauge parameter gives p - 1 tables for each of them.
    for prime in (5, 7, 11, 19):
        roots = {a for a in range(prime) if (a * a + a - 1) % prime == 0}
        assert solutions(prime) == {a: prime - 1 for a in roots}
        assert len(roots) == {5: 1, 7: 0, 11: 2, 19: 2}[prime]
    print(f"oracle passed: 11 tables, 4 braidings, 32 path matrices, {links} links, 4 prime fields")


if __name__ == "__main__":
    main()
