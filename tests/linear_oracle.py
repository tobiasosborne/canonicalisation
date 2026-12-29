#!/usr/bin/env python3
"""Check canon-linear against an independent elimination in Python.

usage: linear_oracle.py CANON_LINEAR

This program shares no code or arithmetic with the Rust solver. It writes
random staged systems as text, computes the reduced echelon form after every
stage by exact fractions, and compares ranks, bases, normal forms and the
rules of every proof. It also checks each answer to a comparison by direct
substitution. Seeds are fixed.
"""

import random
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path


def reduce(rules, vector):
    """Rewrite the greatest columns first. Rules may lead to other rules."""
    rest, result = dict(vector), {}
    while rest:
        column = max(rest)
        value = rest.pop(column)
        if column not in rules:
            result[column] = value
            continue
        for c, v in rules[column].items():
            total = rest.pop(c, 0) + value * v
            if total:
                rest[c] = total
    return result


def echelon(rows):
    """Rules of the reduced echelon form with greatest pivots."""
    rules = {}
    for row in rows:
        row = reduce(rules, row)
        if not row:
            continue
        pivot = max(row)
        value = row.pop(pivot)
        rules[pivot] = {c: -v / value for c, v in row.items()}
    return {p: reduce(rules, rule) for p, rule in rules.items()}


def number(rng, size, denominators):
    value = 0
    while not value:
        value = Fraction(rng.randint(-size, size), rng.randint(1, denominators))
    return value


def vector(rng, columns, terms, size, denominators):
    support = rng.sample(range(columns), min(columns, rng.randint(0, terms)))
    return {c: number(rng, size, denominators) for c in support}


def record(name, terms):
    words = [name, len(terms)]
    for index in sorted(terms):
        words += [index, terms[index]]
    return " ".join(map(str, words)) + "\n"


def system_text(columns, stages):
    rows = sum(map(len, stages))
    body = ("".join(record("row", row) for row in stage) + "stage\n" for stage in stages)
    return f"linear-v1 {columns} {rows} {len(stages)}\n" + "".join(body)


class Reader:
    def __init__(self, text):
        self.tokens = iter(text.split())

    def word(self, expected=None):
        token = next(self.tokens)
        assert expected in (None, token), (expected, token)
        return token

    def number(self):
        return int(self.word())

    def terms(self):
        return {self.number(): Fraction(self.word()) for _ in range(self.number())}

    def end(self):
        assert next(self.tokens, None) is None


def dot(left, right):
    return sum(value * right.get(index, 0) for index, value in left.items())


def combine(rows, coefficients):
    total = {}
    for row, factor in coefficients.items():
        for c, v in rows[row].items():
            total[c] = total.get(c, 0) + factor * v
    return {c: v for c, v in total.items() if v}


def check(run, directory, rng, columns, stages, queries):
    paths = [str(directory / name) for name in ("system", "proof", "queries", "answers")]
    system, proof, vectors, answers = paths
    Path(system).write_text(system_text(columns, stages))
    Path(proof).write_text(run("solve", system))

    rows, forms = [], []
    for stage in stages:
        rows += stage
        forms.append(echelon(rows))
    ranks = " ".join(str(len(rules)) for rules in forms)
    dimensions = " ".join(str(columns - len(rules)) for rules in forms)
    expected = f"verified rank {ranks} dimension {dimensions}\n"
    assert run("check", system, proof) == expected
    final = forms[-1]
    basis = [c for c in range(columns) if c not in final]
    assert [int(line) for line in run("basis", system).split()] == basis

    # The rules of the proof are the new rows of each echelon form.
    text = Reader(Path(proof).read_text())
    text.word("linear-proof-v1")
    assert text.number() == len(stages)
    seen = {}
    for rules in forms:
        text.word("stage")
        new = {}
        for _ in range(text.number()):
            text.word("rule")
            column = text.number()
            new[column] = text.terms()
        assert new == {p: rule for p, rule in rules.items() if p not in seen}
        seen |= new

    Path(vectors).write_text(
        f"linear-vectors-v1 {columns} {len(queries)}\n"
        + "".join(record("vector", query) for query in queries)
    )
    text = Reader(run("reduce", system, vectors))
    text.word("linear-vectors-v1")
    assert (text.number(), text.number()) == (columns, len(queries))
    for query in queries:
        text.word("vector")
        assert text.terms() == reduce(final, query)
    text.end()

    Path(answers).write_text(run("compare", system, vectors))
    text = Reader(Path(answers).read_text())
    text.word("linear-answer-v1")
    assert text.number() == len(queries)
    equal = 0
    for query in queries:
        kind = text.word()
        evidence = text.terms()
        if reduce(final, query):
            assert kind == "different"
            assert not any(dot(row, evidence) for row in rows)
            assert dot(query, evidence) == 1
        else:
            assert kind == "equal"
            assert combine(rows, evidence) == query
            equal += 1
    text.end()
    expected = f"verified {equal} equal {len(queries) - equal} different\n"
    assert run("check-answer", system, vectors, answers) == expected
    return equal, len(queries) - equal


def main():
    producer = sys.argv[1]

    def run(*args):
        done = subprocess.run([producer, *args], capture_output=True, text=True, check=False)
        assert done.returncode == 0, (args, done.stderr)
        return done.stdout

    rng = random.Random(20261229)
    equal = different = systems = 0
    with tempfile.TemporaryDirectory() as name:
        for round in range(60):
            columns = rng.choice([1, 3, 8, 20, 40])
            size, denominators = [(1, 1), (5, 6), (10**12, 1), (10**25, 10**20)][round % 4]
            count = rng.randint(0, 3 * columns // 2)
            rows = [vector(rng, columns, 4, size, denominators) for _ in range(count)]
            # Exact copies, multiples and sums are common in applications.
            for _ in range(count // 4):
                a, b = rng.choice(rows), rng.choice(rows)
                rows.append(combine([a, b], {0: number(rng, 3, 2), 1: number(rng, 3, 2)}))
            rng.shuffle(rows)
            marks = sorted(rng.randint(0, len(rows)) for _ in range(rng.randint(0, 3)))
            marks = [0, *marks, len(rows)]
            stages = [rows[a:b] for a, b in zip(marks, marks[1:])]
            queries = [vector(rng, columns, 5, 9, 4) for _ in range(6)]
            for _ in range(6):
                chosen = vector(rng, len(rows), 4, 9, 4) if rows else {}
                queries.append(combine(rows, chosen))
            e, d = check(run, Path(name), rng, columns, stages, queries)
            systems, equal, different = systems + 1, equal + e, different + d
    assert equal > 100 and different > 100
    print(f"linear oracle: {systems} systems, {equal} equal and {different} different queries")


if __name__ == "__main__":
    main()
