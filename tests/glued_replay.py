"""Replay caller-written quartic slots, then try changing the input or the proof."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from glued_reference import (characters, check_claim, check_input, check_pinned,
                             check_specialised, equal, reference_cases)
from quartic_compact import wired
from quartic_reference import CYCLE, SLOTS, at, flag_move, moved


def problem(mates, cut):
    """Split independently. Each endpoint's rank is among free slots only."""
    base = 4 * cut
    left = [min(i, base) for i in mates[:base]]
    right = [i - base if i >= base else len(mates) - base for i in mates[base:]]
    free = [base + i for i, j in enumerate(right) if j == len(right)]
    joining = [free.index(i) for i in mates[:base] if i >= base]
    rows = (("quartic-gluing-v1", cut, len(mates) // 4 - cut),
            ("left", *left), ("right", *right), ("joining", len(joining), *joining))
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def double_ring(n):
    word = [0] * (4 * n)
    for v in range(n):
        for s in range(2):
            i, j = 4 * v + s, 4 * ((v + 1) % n) + 2 + s
            word[i], word[j] = j, i
    return tuple(word)


def seeded_words():
    """The same reproducible shuffle and all cuts as tests/glued.rs."""
    seed = 0x4269616e63686901
    for n in range(8):
        for cut in range(n + 1):
            flags = list(range(4 * n))
            for i in range(1, len(flags)):
                seed = (6364136223846793005 * seed + 1) % 2**64
                j = (seed >> 32) % (i + 1)
                flags[i], flags[j] = flags[j], flags[i]
            word = [0] * len(flags)
            for i, j in zip(flags[::2], flags[1::2]):
                word[i], word[j] = j, i
            yield tuple(word), cut


def edges(mates):
    return Counter(tuple(sorted((i // 4, j // 4))) for i, j in enumerate(mates) if i < j)


def wick_routes(quartic):
    """Place every ordered half-cut on the small atlas, once per marked class."""
    for n in range(2, 5):
        cut = n // 2
        atlas = subprocess.check_output([quartic, "export", str(n)], text=True, timeout=20)
        for row in atlas.splitlines():
            _, *triangle, order, dimension = map(int, row.split())
            word = wired(n, triangle)
            seen = set()
            for p in permutations(range(n)):
                candidate = moved(word, flag_move(p, [SLOTS] * n))
                key = tuple(sorted(edges(candidate).items()))
                if key in seen:
                    continue
                for q in permutations(range(n)):
                    if all((i < cut) == (j < cut) for i, j in enumerate(q)):
                        image = moved(candidate, flag_move(q, [SLOTS] * n))
                        seen.add(tuple(sorted(edges(image).items())))
                yield candidate, cut, order, dimension


def symmetry(mates, start, end, cut=None):
    """Count all vertex images, loop flips, parallel edges and free slots directly."""
    vertices = range(start, end)
    wires = {e: k for e, k in edges(mates).items() if all(i in vertices for i in e)}
    free = Counter(i // 4 for i, j in enumerate(mates)
                   if i // 4 in vertices and j // 4 not in vertices)
    lifts = prod(factorial(k) * (2**k if v == w else 1) for (v, w), k in wires.items())
    total = pinned = 0
    for perm in permutations(vertices):
        p = dict(zip(vertices, perm))
        if cut is not None and any((v < cut) != (p[v] < cut) for v in vertices):
            continue
        if all(wires.get(tuple(sorted((p[v], p[w])))) == k for (v, w), k in wires.items()):
            total += 1
            pinned += all(p[v] == v for v in free)
    order = total * lifts * prod(map(factorial, free.values()))
    kernel = pinned * lifts
    return order, order // kernel, kernel


def check_larger(quartic, mates, cut, rows):
    n = len(mates) // 4
    if n <= 8:
        full = symmetry(mates, 0, n)[0]
        marked = symmetry(mates, 0, n, cut)[0]
        left, right = symmetry(mates, 0, cut), symmetry(mates, cut, n)
    elif mates == tuple(i ^ 1 for i in range(48)):  # Twelve double loops.
        full = 8**12 * factorial(12)
        piece = 8**6 * factorial(6)
        left = right = (piece, 1, piece)
        marked = piece**2
    else:  # Six four-line components with their ends on opposite sides.
        equal(mates, tuple(reversed(range(48))), "six reversed components")
        marked = 24**6 * factorial(6)
        full = 2**6 * marked
        left = right = (marked, marked, 1)
    orders = (full, 24**n * factorial(n) // full, marked, full // marked, left[0] * right[0] // marked)
    for i, expected in enumerate((orders, left, right), 4):
        equal(tuple(map(int, rows[i].split()[1:])), expected, rows[i])

    # The specialised command prints only the nonzero ordinary basis terms.
    rep = tuple(map(int, rows[2].split()[1:]))
    start = next(i for i, line in enumerate(rows) if line.startswith("basis "))
    terms = []
    for line in rows[start + 1:]:
        mask, a, b = map(int, line.split())
        if a:
            local = [CYCLE if mask >> v & 1 else SLOTS for v in range(n)]
            word = moved(rep, flag_move(range(n), local))
            terms.append(f"{a}/{b} * {list(word)}")
    output = subprocess.check_output([quartic, "ordinary-reduce", *map(str, mates)],
                                     text=True, timeout=20).splitlines()
    equal(output[0], f"mates {list(rep)}", "specialised representative")
    equal(output[2:], terms or ["zero"], "specialised reduction")


UNVERIFIED = "certificate does not verify against this gluing"


class Replay:
    def __init__(self, directory, args):
        self.args = args
        self.source = directory / "caller"
        self.claim = directory / "answer"
        self.rejections = Counter()

    def run(self, mates, cut):
        source = problem(mates, cut)
        self.source.write_text(source)
        subprocess.run([self.args.glued, "certify", self.source, self.claim], check=True, timeout=20)
        equal(self.source.read_text(), source, "unchanged problem")
        rows = self.claim.read_text().splitlines()
        equal(tuple(map(int, rows[1].split()[1:])), mates, "closed word")
        output = subprocess.check_output([self.args.checker, self.source, self.claim],
                                         text=True, timeout=60).splitlines()
        basis = next(i for i, line in enumerate(rows) if line.startswith("basis "))
        equal(output, [f"verified {len(mates)//4} vertices", *rows[4:8], *rows[basis:]], "replay")
        return source, rows

    def reject(self, category, label, source, rows, *, typed=False):
        """With typed set, a syntax error is not an acceptable reason."""
        self.source.write_text(source)
        self.claim.write_text("\n".join(rows) + "\n")
        result = subprocess.run([self.args.checker, self.source, self.claim],
                                capture_output=True, text=True, timeout=20)
        if result.returncode != 1 or result.stdout or not result.stderr.startswith("canon-glued-check:"):
            raise ValueError(f"{label} did not fail cleanly: {result}")
        if typed:
            equal(result.stderr.strip(), f"canon-glued-check: {UNVERIFIED}", f"{label} reason")
        self.rejections[category] += 1


def check_ranks(case, pinned):
    """The loop vertex has a unique free slot. The other three can permute."""
    source, rows = case
    local = list(map(int, source.splitlines()[2].split()[1:]))
    legs = [i for i, j in enumerate(local) if j == len(local)]
    header = next(i for i, line in enumerate(rows) if line.startswith("right-generators "))
    count = int(rows[header].split()[1])
    image = {tuple(range(4))}
    for row in rows[header + 1:header + 1 + count]:
        g = list(map(int, row.split()))
        p = tuple(legs.index(g[i]) for i in legs)
        image.add(p)
    while True:
        closure = {tuple(p[i] for i in q) for p in image for q in image}
        if closure == image:
            break
        image = closure
    equal(image, {p for p in permutations(range(4)) if p[pinned] == pinned}, "rank action")
    equal(rows[6], "right 12 6 2", "image and kernel")


def check_relations(samples):
    """Apply local equations on each piece, carrying the attached endpoints."""
    def value(word):
        rows = samples[word][1]
        _, a, b = map(int, rows[-1].split())
        return Fraction(a, b)

    def alternating(word):
        return {"+": 1, "-": -1, "0": 0}[samples[word][1][7].split()[1]]

    for word in samples:
        for side in (0, 1):
            for p, sign in (((1, 0, 2, 3), -1), ((0, 1, 3, 2), -1), ((2, 3, 0, 1), 1)):
                image = moved(word, at(side, p))
                equal(value(image), sign * value(word), "pair symmetry")
                equal(alternating(image), sign * alternating(word), "alternating symmetry")
            step = at(side, CYCLE)
            first = moved(word, step)
            equal(value(word) + value(first) + value(moved(first, step)), 0, "cyclic identity")


def corruptions(replay, source, rows):
    def change(i, j, value):
        changed = rows.copy()
        fields = changed[i].split()
        fields[j] = str(value)
        changed[i] = " ".join(fields)
        replay.reject("fields", (i, j, value), source, changed)

    for i in range(1, 8):
        for j, field in enumerate(rows[i].split()[1:], 1):
            change(i, j, ("+" if field != "+" else "-") if i == 7 else int(field) + 1)
    # Syntactically valid permutation with the wrong image.
    replay.reject("fields", "wrong transport", source, [*rows[:3], "transport 1 0 2 3 4 5 6 7", *rows[4:]])
    # Valid matching and transport, but the paired slots are no longer in
    # standard order. Pair exchange on the right preserves all five signs.
    noncanonical = rows.copy()
    noncanonical[2:4] = ["representative 6 7 4 5 2 3 0 1", "transport 0 1 2 3 6 7 4 5"]
    replay.reject("fields", "noncanonical image", source, noncanonical)
    for i, line in enumerate(rows):
        if "-generators" not in line:
            continue
        name, count = line.split()
        count = int(count)
        for j in range(i + 1, i + 1 + count):
            for op in ("drop", "duplicate", "alter"):
                changed = rows.copy()
                if op == "drop":
                    del changed[j]
                    changed[i] = f"{name} {count - 1}"
                elif op == "duplicate":
                    changed.insert(j, changed[j])
                    changed[i] = f"{name} {count + 1}"
                else:
                    # Replacing an essential generator with the identity preserves syntax.
                    changed[j] = " ".join(map(str, range(len(rows[j].split()))))
                replay.reject("generators", (name, j, op), source, changed)
    change(-2, 1, 0)
    for j, bad in [(0, 0), (0, 4), (1, 2), (2, 3), (2, 0)]:
        change(-1, j, bad)
    replay.reject("fields", "unreduced", source, [*rows[:-1], "1 -4 2"])
    for bad in (source.replace("v1", "v2"), source.replace("left 4", "left", 1),
                source.replace("right 4", "right 5"), source.replace("0 1 2 3", "0 1 2 4"),
                source.replace("0 1 2 3", "0 1 2 2"), source.replace("joining 4", "joining 5"),
                source.replace("left 4", "left 0"), source.replace("right 4", "right 1"),
                source + "junk", problem(tuple(i ^ 1 for i in range(52)), 6),
                problem(double_ring(16), 8)):
        replay.reject("malformed", bad, bad, rows)
        result = subprocess.run([replay.args.glued, "certify", replay.source, replay.claim],
                                capture_output=True, timeout=20)
        equal(result.returncode, 1, "producer rejected malformed problem")
    for bad in (["glued-v2", *rows[1:]], rows[:-1], [*rows, "junk"],
                [*rows[:-1], "1 -_2 1"], [*rows[:-1], "1 -2 -1"]):
        replay.reject("malformed", bad[0], source, bad)


def with_generators(rows, name, moves):
    header = next(i for i, line in enumerate(rows) if line.startswith(f"{name}-generators "))
    end = header + 1 + int(rows[header].split()[1])
    return [*rows[:header], f"{name}-generators {len(moves)}",
            *(" ".join(map(str, g)) for g in moves), *rows[end:]]


def read_generators(rows, name):
    header = next(i for i, line in enumerate(rows) if line.startswith(f"{name}-generators "))
    return [tuple(map(int, line.split()))
            for line in rows[header + 1:header + 1 + int(rows[header].split()[1])]]


def false_claims(replay, loops, signed, one, two):
    """Well-formed claims whose orders multiply correctly. Each must reach the
    typed check, so no parser error can stand in for a missing test."""
    def reject(label, source, rows):
        replay.reject("false claims", label, source, rows, typed=True)

    # Every wrong value of every sign. The inputs show +, - and 0.
    seen = set()
    for source, rows in signed:
        fields = rows[7].split()
        seen.update(fields[1:])
        for i in range(1, 6):
            for value in {"+", "-", "0"} - {fields[i]}:
                changed = [*fields[:i], value, *fields[i + 1:]]
                reject(("sign", i, value), source, [*rows[:7], " ".join(changed), *rows[8:]])
    equal(seen, {"+", "-", "0"}, "sign cases")

    source, rows = loops
    full, marked = (read_generators(rows, name) for name in ("full", "marked"))
    # Exchange the two closed groups, with and without consistent orders.
    for name, moves, orders in (("marked", full, "orders 16 72 16 1 1"),
                                ("full", marked, "orders 8 144 8 1 2")):
        changed = with_generators(rows, name, moves)
        reject((name, "group"), source, changed)
        reject((name, "group and orders"), source, [*changed[:4], orders, *changed[5:]])
    # Forget a loop flip on one side. Its boundary image keeps order two and
    # all index equations hold after halving the marked order.
    for name, row, offset in (("left", 5, 0), ("right", 6, 4)):
        moves = read_generators(rows, name)
        rest = [g for g in moves if g != (1, 0, 2, 3)]
        equal(len(moves) - len(rest), 1, "loop flip")
        lost = with_generators(rows, name, rest)
        reject((name, "lost flip"), source, lost)
        lost[row] = f"{name} 2 2 1"
        reject((name, "lost flip and kernel"), source, lost)
        flip = tuple(offset + 1 - (i - offset) if 0 <= i - offset < 2 else i for i in range(8))
        equal(flip in marked, True, "marked loop flip")
        lost = with_generators(lost, "marked", [g for g in marked if g != flip])
        lost[4] = "orders 16 72 4 4 2"
        reject((name, "lost flip throughout"), source, lost)

    # The same closed word at two cuts. The marked groups have equal order.
    for (source, rows), (_, other) in ((one, two), (two, one)):
        equal((rows[1:4], rows[4].split()[3]), (other[1:4], other[4].split()[3]), "one word, two cuts")
        reject("marked group of the other cut", source,
               with_generators(rows, "marked", read_generators(other, "marked")))


def exercise(replay):
    check_pinned()
    actions = characters()
    samples = {}
    counts = Counter()
    for mates, rep, mask, coefficient in reference_cases():
        source, rows = replay.run(mates, 1)
        children = check_input(replay.source, mates)
        check_claim(replay.claim, mates, children, rep, actions, mask, coefficient)
        check_specialised(replay.args.quartic, mates, rep, actions, mask, coefficient)
        counts[children[0].count(4)] += 1
        samples[mates] = (source, rows)
    equal(counts, {4: 24, 2: 72, 0: 9}, "all cuts")
    check_relations(samples)
    print(f"Replayed {sum(counts.values())} labelled pairings by boundary size {dict(counts)}.")

    def extra(mates, cut):
        source, rows = replay.run(mates, cut)
        check_larger(replay.args.quartic, mates, cut, rows)
        return source, rows

    routes = Counter()
    for mates, cut, order, dimension in wick_routes(replay.args.quartic):
        _, rows = extra(mates, cut)
        equal(int(rows[4].split()[1]), order, "atlas flag order")
        equal(f"basis {dimension}" in rows, True, "atlas dimension")
        routes[len(mates) // 4] += 1
    equal(routes, {2: 3, 3: 11, 4: 58}, "Wick routes")
    for mates, cut in seeded_words():
        extra(mates, cut)
    extra(tuple(reversed(range(48))), 6)
    extra(tuple(i ^ 1 for i in range(48)), 6)
    extra(double_ring(8), 4)
    ring = double_ring(3)
    one = extra(ring, 1)
    two = extra(ring, 2)
    print(f"Checked Wick routes {dict(routes)}, 36 seeded cuts, two rings and both degree-12 cases.")

    square = samples[4, 5, 6, 7, 0, 1, 2, 3]
    loops = samples[1, 0, 6, 7, 5, 4, 2, 3]
    corruptions(replay, *square)
    # Composition needs the attachment. Rotate three right slots and carry the
    # joining to obtain a cyclic identity. Renumber the legs instead and all
    # three terms are the square, whose claim fails on the rotated joinings.
    word, terms = (4, 5, 6, 7, 0, 1, 2, 3), []
    for _ in range(3):
        source, rows = samples[word]
        _, a, b = map(int, rows[-1].split())
        terms.append(Fraction(a, b))
        if terms[1:]:
            replay.reject("substitutions", "renumbered legs", source, square[1], typed=True)
        word = moved(word, at(1, CYCLE))
    equal((terms, 3 * terms[0]), ([-2, 1, 1], -6), "attached and renumbered cyclic terms")
    odd = (5, 4, 6, 7, 1, 0, 2, 3)
    false_claims(replay, loops, (square, loops, samples[odd], extra(odd, 2)), one, two)

    # Move free slots on just the right, retaining the rank-to-rank identity.
    # A pure rank change conjugates the image and leaves both orders invariant.
    reranked = samples[1, 0, 4, 6, 2, 7, 3, 5]
    equal(loops[1][6], "right 4 2 2", "pinned kernel with a loop")
    equal(reranked[1][6], loops[1][6], "pinned kernel after reordering")
    # Move the vertex with a single free leg from first to last on the right.
    word = (7, 9, 10, 11, 5, 4, 8, 0, 6, 1, 2, 3)
    first = extra(word, 1)
    last = extra(moved(word, flag_move((0, 2, 1), [SLOTS] * 3)), 1)
    check_ranks(first, 0)
    check_ranks(last, 3)
    for name, a, b in (("other pairing", square, loops),
                       ("other fixed rank", first, last),
                       ("other joining", square, samples[5, 4, 6, 7, 1, 0, 2, 3]),
                       ("other right legs", loops, reranked),
                       ("other cut", one, two)):
        replay.reject("substitutions", name, a[0], b[1])
        replay.reject("substitutions", name, b[0], a[1])
    print(f"Rejected {sum(replay.rejections.values())} mutations {dict(replay.rejections)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("glued", "quartic", "checker"):
        parser.add_argument(name, type=Path)
    with TemporaryDirectory(prefix="glued-replay-") as directory:
        exercise(Replay(Path(directory), parser.parse_args()))


if __name__ == "__main__":
    main()
