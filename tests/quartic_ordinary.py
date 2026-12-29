"""Test the ordinary basis checker with an independent oracle and with mutations.

Run with python3 tests/quartic_ordinary.py CHECKER PRODUCER [--degree N] [--seed S].
CHECKER is the built quartic-ordinary program and PRODUCER the built quartic
example.

The oracle is the one of quartic_compact.py. It solves the literal curvature
relations for all contractions of up to three tensors. Every set of words of
the right size is expanded in the exported basis of its diagram. The checker
must accept the set exactly when the determinant is a quotient of two odd
integers. Sets with a nonzero even determinant are rational bases too. The
checker rejects them, because it works modulo two.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import combinations
import random
import subprocess

from quartic_compact import COUNTS, CYCLE, Space, at, malformed, moved, wired

INVALID = "invalid basis row"
MALFORMED = "malformed basis row"


def contraction(n, mate, word):
    """Read tensor v as a c d b when digit v of the word is set."""
    return moved(mate, [s for v in range(n)
                        for s in at(n, v, CYCLE if word >> v & 1 else range(4))[4 * v:4 * v + 4]])


def rows(data):
    """Split an export into triangles, orders and words."""
    for text in data.decode().splitlines():
        xs = [int(x) for x in text.split()]
        k = xs[0] * (xs[0] + 1) // 2 + 1
        assert xs[k + 1] == len(xs) - k - 2
        yield xs[1:k], xs[k], xs[k + 2:]


def line(n, triangle, order, words, dim=None):
    return " ".join(map(str, [n, *triangle, order, len(words) if dim is None else dim, *words]))


def determinant(matrix):
    matrix = [list(row) for row in matrix]
    result = Fraction(1)
    for i in range(len(matrix)):
        j = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if j is None:
            return Fraction(0)
        if j != i:
            matrix[i], matrix[j] = matrix[j], matrix[i]
            result = -result
        result *= matrix[i][i]
        for row in matrix[i + 1:]:
            c = row[i] / matrix[i][i]
            for k in range(i, len(matrix)):
                row[k] -= c * matrix[i][k]
    return result


def oracle(n, table):
    """Yield every set of words for every diagram with its determinant."""
    space = Space(n)
    assert sum(len(words) for *_, words in table) == space.dimension == COUNTS[n][1]
    forms = []
    for triangle, _, _ in table:
        mate = wired(n, triangle)
        forms.append([space.remainder(space.vector([(1, contraction(n, mate, word))]))
                      for word in range(2 ** n)])
    for i, (_, _, words) in enumerate(table):
        def minor(chosen, classes):
            return determinant([[forms[i][word].get(k, 0) for k in classes] for word in chosen])

        # Compare all sets in coordinates on which the exported words are independent.
        support = sorted({k for form in forms[i] for k in form})
        classes = next(ks for ks in combinations(support, len(words)) if minor(words, ks))
        for chosen in combinations(range(2 ** n), len(words)):
            value = minor(chosen, classes) / minor(words, classes)
            # The exported words have odd values, so no denominator is even.
            assert value.denominator % 2, (i, chosen)
            yield i, chosen, value
    # Adding the exported words to the relations removes one dimension each time.
    for form, (*_, words) in zip(forms, table):
        for word in words:
            assert space.add(form[word]), word


def damaged(n, row, rng):
    """Change one row. Yield the text and the reason for its rejection."""
    triangle, order, words = row
    for m in (0, order + 1, 2 * order, order + 2 ** 64):
        yield line(n, triangle, m, words), INVALID
    i = rng.randrange(len(triangle))
    yield line(n, [t + (i == j) for j, t in enumerate(triangle)], order, words), INVALID
    yield line(n + 1, triangle, order, words), INVALID
    # One word too many, new or repeated.
    fresh = [s for s in range(2 ** n) if s not in words]
    if fresh:
        yield line(n, triangle, order, [*words, rng.choice(fresh)]), INVALID
    if not words:
        return
    yield line(n, triangle, order, [*words, words[0]]), INVALID
    i = rng.randrange(len(words))
    word = words[i]
    for new in (word + 2 ** n, 2 ** n, word + 2 ** 64, 2 ** 200):
        yield line(n, triangle, order, [*words[:i], new, *words[i + 1:]]), INVALID
    yield line(n, triangle, order, words[:i] + words[i + 1:]), INVALID
    if len(words) > 1:
        yield line(n, triangle, order, [*words[:i], words[i - 1], *words[i + 1:]]), INVALID
    # The exported words come first in the lexicographic order. A skipped word
    # is a combination modulo two of the exported ones in front of it.
    skipped = [(i, s) for i, word in enumerate(words) for s in fresh if s < word]
    for i, s in rng.sample(skipped, min(4, len(skipped))):
        yield line(n, triangle, order, [*words[:i], s, *words[i + 1:]]), INVALID
    yield line(n, triangle, order, words, len(words) + 1), MALFORMED
    yield line(n, triangle, order, words, len(words) - 1), MALFORMED
    yield line(n, triangle, order, [*words[:i], -1, *words[i + 1:]]), MALFORMED


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checker")
    parser.add_argument("producer")
    parser.add_argument("--degree", type=int, default=7)
    parser.add_argument("--seed", type=int, default=20261229)
    options = parser.parse_args()
    rng = random.Random(options.seed)

    def export(command, n):
        return subprocess.check_output([options.producer, command, str(n)])

    def run(n, lines):
        data = "".join(text + "\n" for text in lines).encode()
        return subprocess.run([options.checker, str(n)], input=data, capture_output=True)

    def accept(case):
        n, lines = case
        result = run(n, lines)
        message = "verified degree {}: {} diagrams, {} basis elements\n".format(n, *COUNTS[n])
        if result.returncode or result.stdout.decode() != message:
            raise RuntimeError(f"degree {n}: {result.stdout!r} {result.stderr!r}")

    def reject(case):
        n, lines, reason = case
        result = run(n, lines)
        if result.returncode != 1 or result.stdout or reason not in result.stderr.decode():
            raise RuntimeError(f"degree {n}, expected {reason!r}: {result.stdout!r} {result.stderr!r}")

    good, bad = [], []
    for n in range(1, 4):
        lines = export("ordinary-basis", n).decode().splitlines()
        table = list(rows(export("ordinary-basis", n)))
        kinds = Counter()
        for i, chosen, value in oracle(n, table):
            triangle, order, _ = table[i]
            changed = [*lines[:i], line(n, triangle, order, chosen), *lines[i + 1:]]
            if value and value.numerator % 2:
                kinds["odd"] += 1
                good.append((n, changed))
            else:
                kinds["even" if value else "zero"] += 1
                bad.append((n, changed, f"{INVALID} {i + 1}\n"))
        print(f"oracle: degree {n} has {COUNTS[n][1]} independent contractions, and "
              f"{kinds['odd']} odd, {kinds['even']} even and {kinds['zero']} zero determinants",
              flush=True)
    for n in range(options.degree + 1):
        data = export("ordinary-basis", n)
        lines = data.decode().splitlines()
        table = list(rows(data))
        accept((n, lines))
        # The order of the rows and of the words does not matter.
        accept((n, [line(n, triangle, order, rng.sample(words, len(words)))
                    for triangle, order, words in rng.sample(table, len(table))]))
        # The compact basis describes the same diagrams.
        width = 3 + n * (n + 1) // 2
        compact = export("basis", n).decode().splitlines()
        assert [x.split()[:width] for x in compact] == [x.split()[:width] for x in lines]
        print(f"accepted degree {n}: {COUNTS[n][0]} diagrams, {COUNTS[n][1]} elements", flush=True)
        if not 1 <= n <= 6:
            continue
        for i in rng.sample(range(len(table)), min(8, len(table))):
            for text, reason in damaged(n, table[i], rng):
                bad.append((n, [*lines[:i], text, *lines[i + 1:]], f"{reason} {i + 1}\n"))
            bad.append((n, lines[:i] + lines[i + 1:], "orbit sizes add to"))
            bad.append((n, [*lines, lines[i]], "orbit sizes add to"))
        i = len(lines) // 2
        for text in malformed(lines[i]):
            bad.append((n, [*lines[:i], text, *lines[i + 1:]], f"basis row {i + 1}\n"))
        # Two rows with orbits of the same size.
        for i, row in enumerate(table):
            j = next((j for j in range(i) if table[j][1] == row[1]), None)
            if j is not None:
                bad.append((n, [*lines[:i], lines[j], *lines[i + 1:]], "same fingerprint"))
                break
    bad.append((13, [], "degree exceeds 12"))
    with ThreadPoolExecutor(3) as pool:
        print(f"accepted {len(list(pool.map(accept, good)))} sets of words with an odd determinant")
        print(f"rejected {len(list(pool.map(reject, bad)))} damaged files for the expected reason")


if __name__ == "__main__":
    main()
