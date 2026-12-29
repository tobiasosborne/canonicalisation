#!/usr/bin/env python3
"""Compare canon-linear with SymPy's exact sparse elimination.

usage: linear_sympy.py LINEAR_BENCH CANON_LINEAR [family size]...

LINEAR_BENCH is the example `linear_bench`, which writes the systems. SymPy
receives the columns in reverse order, so its reduced row echelon form has
the same pivots. The script compares the complete forms before it reports
times. SymPy's time excludes parsing. The Rust time is that of the process
`canon-linear solve`, with parsing, all checks and output of the proof.
"""

import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import sympy
from sympy import QQ
from sympy.polys.matrices import DomainMatrix

DEFAULT = "schouten 4 schouten 5 local 1000 scattered 600 dense 30".split()


def read_system(text):
    tokens = iter(text.split())
    assert next(tokens) == "linear-v1"
    columns, rows, _ = (int(next(tokens)) for _ in range(3))
    entries = {}
    for token in tokens:
        if token == "row":
            row = {}
            for _ in range(int(next(tokens))):
                column = int(next(tokens))
                value = Fraction(next(tokens))
                row[columns - 1 - column] = QQ(value.numerator, value.denominator)
            if row:
                entries[len(entries)] = row
    return columns, rows, entries


def read_rules(text):
    tokens = iter(text.split())
    rules = {}
    for token in tokens:
        if token == "rule":
            column = int(next(tokens))
            count = int(next(tokens))
            rules[column] = {int(next(tokens)): Fraction(next(tokens)) for _ in range(count)}
    return rules


def main():
    bench, producer, *cases = sys.argv[1:]
    cases = cases or DEFAULT
    print(f"# sympy {sympy.__version__}, ground types {sympy.external.gmpy.GROUND_TYPES}")
    print("family,size,columns,rows,rank,rust_ms,sympy_ms")
    for family, size in zip(cases[::2], cases[1::2]):
        with tempfile.TemporaryDirectory() as name:
            path = Path(name) / "system"
            with path.open("w") as out:
                subprocess.run([bench, "--write", family, size], stdout=out, check=True)
            start = time.perf_counter()
            done = subprocess.run([producer, "solve", path], capture_output=True, check=True)
            rust = time.perf_counter() - start
            columns, rows, entries = read_system(path.read_text())
        matrix = DomainMatrix(entries, (len(entries), columns), QQ)
        start = time.perf_counter()
        form, pivots = matrix.rref()
        python = time.perf_counter() - start
        rules = read_rules(done.stdout.decode())
        assert {columns - 1 - p for p in pivots} == set(rules)
        form = form.rep.to_sdm() if hasattr(form.rep, "to_sdm") else form.rep
        for i, pivot in enumerate(pivots):
            row = {
                columns - 1 - c: -Fraction(int(v.numerator), int(v.denominator))
                for c, v in form[i].items()
                if c != pivot
            }
            assert row == rules[columns - 1 - pivot], (family, size, pivot)
        times = f"{1e3 * rust:.1f},{1e3 * python:.1f}"
        print(f"{family},{size},{columns},{rows},{len(pivots)},{times}", flush=True)


if __name__ == "__main__":
    main()
