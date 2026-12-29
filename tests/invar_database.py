#!/usr/bin/env python3
"""Compare canon-invar with the published database of the Invar package.

usage: invar_database.py CANON_INVAR DATABASE [--dimension 4] CASE...

DATABASE is the directory `Riemann` of a copy that you downloaded yourself
from https://xact.es/Invar. It is licensed separately and is not part of this
repository. A case is a list such as 0,1,3, or 0,1,1* with a dual tensor.

For each case and all cases that commutators lead to, this program checks:

1. the least words are exactly the published canonical permutations,
2. the published rules of each step reduce every one of our relations to zero,
3. both leave the same number of independent scalars after each step.

By 2 our relations follow from the published ones, and by 3 both span the same
space. The rules are applied modulo the prime 2^61 - 1. A relation that fails
is certainly wrong. A wrong one could pass only if that prime divides all of
its remaining coefficients. As a control, each relation of a sample has to fail
after a change of one coefficient.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

PRIME = 2**61 - 1
STAGES = ["cyclic", "bianchi", "commute", "dimension"]
ATOM = re.compile(r"(Dual)?RInv\[\{([\d,]+)\},(\d+)\](?:\^(\d+))?")


def slots(case):
    orders, dual = case
    return [4 + k for k in orders] + [4] * dual


class Database:
    """Scalars are triples of derivative orders, dual flag and number."""

    def __init__(self, root):
        self.root = Path(root)
        self.files = {}
        self.numbers = {}
        self.known = {}

    def path(self, step, case):
        orders, dual = case
        name = ("D" if dual else "R") + "Inv-" + "_".join(map(str, orders))
        suffix = f"{step}_4" if step > 4 else str(step)
        return self.root / suffix / f"{name}-{suffix}"

    def words(self, case):
        """The number of each word, from the permutation in cycle notation."""
        if case not in self.numbers:
            size = sum(slots(case))
            table = {}
            lines = self.path(1, case).read_text().splitlines()
            for number, line in enumerate(filter(str.strip, lines), 1):
                image = list(range(size + 1))
                for cycle in re.findall(r"\[([\d,]+)\]", line):
                    cycle = [int(x) for x in cycle.split(",")]
                    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
                        image[a] = b
                table[tuple((image[i] - 1) // 2 for i in range(1, size + 1))] = number
            self.numbers[case] = table
        return self.numbers[case]

    def rule(self, step, scalar):
        case, number = scalar
        if (step, case) not in self.files:
            rules = {}
            for line in self.path(step, case).read_text().splitlines():
                if line.strip():
                    left, right = line.split("->")
                    rules[int(ATOM.search(left)[3])] = parse(right)
            self.files[step, case] = rules
        return self.files[step, case].get(number)

    def is_free(self, step, scalar):
        return all(self.rule(s, scalar) is None for s in range(2, step + 1))

    def normal(self, step, scalar):
        """Rewrites one scalar by the rules of the steps up to this one."""
        key = step, scalar
        if key not in self.known:
            rules = (self.rule(s, scalar) for s in range(2, step + 1))
            rule = next((r for r in rules if r is not None), None)
            result = {(scalar,): 1}
            if rule is not None:
                result = self.combine(step, rule.items())
            self.known[key] = result
        return self.known[key]

    def product(self, step, scalars):
        total = {(): 1}
        for scalar in scalars:
            factor, old, total = self.normal(step, scalar), total, {}
            for x, a in old.items():
                for y, b in factor.items():
                    key = tuple(sorted(x + y))
                    total[key] = (total.get(key, 0) + a * b) % PRIME
        return total

    def combine(self, step, terms):
        total = {}
        for scalars, coefficient in terms:
            for key, value in self.product(step, scalars).items():
                total[key] = (total.get(key, 0) + coefficient * value) % PRIME
        return {key: value for key, value in total.items() if value}


def number(text):
    top, _, bottom = text.partition("/")
    return int(top) * pow(int(bottom or 1), -1, PRIME) % PRIME


def parse(text):
    """Reads a sum of products of scalars with rational coefficients."""
    # The sign of the metric occurs as `sigma`. We take a Riemannian metric.
    text = re.sub(r"\s", "", text).replace("sigma", "1")
    result = {}
    if text == "0":
        return result
    # Split at signs outside of parentheses and braces.
    for sign, body in re.findall(r"([+-]?)((?:\([^()]*\)|\{[^{}]*\}|[^()+{}-])+)", text):
        coefficient = -1 if sign == "-" else 1
        scalars = []
        for match in ATOM.finditer(body):
            case = tuple(map(int, match[2].split(","))), bool(match[1])
            scalars += [(case, int(match[3]))] * int(match[4] or 1)
        rest = ATOM.sub("1", body)
        if not re.fullmatch(r"[\d()*/-]*", rest):
            raise ValueError(f"cannot read {body}")
        divisor = re.search(r"\)/(\d+)$", rest)
        if divisor:
            coefficient *= number(f"1/{divisor[1]}")
            rest = rest[: divisor.start()]
        rest = rest.strip("()")
        if rest.startswith("-"):
            coefficient, rest = -coefficient, rest[1:]
        for factor in filter(None, rest.split("*")):
            coefficient *= number(factor)
        key = tuple(sorted(scalars))
        result[key] = (result.get(key, 0) + coefficient) % PRIME
    return result


def read_column(database, text):
    """Finds the published numbers of the parts of a product."""
    scalars = []
    for part in text.split(" . "):
        factors = re.findall(r"([RE])\(([^()]*)\)", part)
        factors = [(kind, re.split("[,;]", names)) for kind, names in factors]
        orders = tuple(len(names) - 4 for kind, names in factors if kind == "R")
        case = orders, factors[-1][0] == "E"
        seen = {}
        word = tuple(seen.setdefault(n, len(seen)) for _, names in factors for n in names)
        scalars.append((case, database.words(case)[word]))
    return tuple(sorted(scalars))


def read_system(path):
    """Reads the rows of each stage of a `linear-v1` file."""
    tokens = iter(path.read_text().split())
    assert next(tokens) == "linear-v1"
    for _ in range(3):
        next(tokens)
    stages, rows = [], []
    for token in tokens:
        if token == "stage":
            stages.append(rows)
            rows = []
            continue
        assert token == "row"
        count = int(next(tokens))
        rows.append([(int(next(tokens)), number(next(tokens))) for _ in range(count)])
    return stages


def check(program, database, case, options):
    with tempfile.TemporaryDirectory() as directory:
        call = [program, "export", case, directory, *options]
        subprocess.run(call, check=True)
        columns = Path(directory, "columns").read_text().splitlines()
        columns = [read_column(database, text) for text in columns]
        stages = read_system(Path(directory, "system"))
    summary = subprocess.run(
        [program, "solve", case, *options], check=True, capture_output=True, text=True
    ).stdout.splitlines()[2:]
    counts = [[int(n) for n in line.split()[2:]] for line in summary]
    # All words of the connected scalars have to occur.
    ours = {}
    for column in columns:
        if len(column) == 1:
            ours.setdefault(column[0][0], set()).add(column[0][1])
    for part, numbers in ours.items():
        assert len(numbers) == len(database.words(part)), f"other words in {part}"
    for step, rows in enumerate(stages, 2):
        name = STAGES[step - 2]
        for index, row in enumerate(rows):
            terms = [(columns[c], v) for c, v in row]
            rest = database.combine(step, terms)
            assert not rest, f"{case}: the published rules refute {name} relation {index}"
            # A change of one coefficient must not pass unless the scalar vanishes.
            if index % 50 == 0 and database.product(step, terms[0][0]):
                (scalars, value), *others = terms
                changed = [(scalars, value + 1), *others]
                assert database.combine(step, changed), "an altered relation passes"
        free = sum(all(database.is_free(step, s) for s in column) for column in columns)
        left = sum(line[step - 1] for line in counts)
        assert free == left, f"{case} {name}: {left} scalars, published {free}"
        print(f"{case:10} {name:10} {len(rows):6} relations {left:6} scalars", flush=True)


def main():
    arguments = sys.argv[1:]
    options = []
    if "--dimension" in arguments:
        place = arguments.index("--dimension")
        options = arguments[place : place + 2]
        del arguments[place : place + 2]
    if len(arguments) < 3 or options not in ([], ["--dimension", "4"]):
        sys.exit(__doc__)
    program, root, *cases = arguments
    database = Database(root)
    for case in cases:
        check(program, database, case, options)
    print(f"verified {len(cases)} cases")


if __name__ == "__main__":
    main()
