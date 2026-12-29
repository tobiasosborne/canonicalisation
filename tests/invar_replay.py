"""Reconstruct marked Riemann identities and check their staged quotients in Lean."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from linear_replay import checked, invalid
from roundtrip import line, require


# Table 1, arXiv:0802.1274. From Invars to 4D, excluding products and
# before identities involving products of duals (the paper's last column).
CONNECTED = {
    "0,0": [3, 2, 2, 2, 2],
    "2": [2, 2, 1, 1, 1],
    "0,0,0": [9, 5, 5, 5, 3],
    "0,2": [12, 9, 5, 3, 3],
    "1,1": [12, 9, 4, 4, 4],
    "0,1,1": [125, 63, 23, 23, 17],
    "0,0,1,1": [1749, 564, 194, 194, 76],
    "0,1,3": [3099, 1387, 442, 53, 42],
}
PRODUCTS = {
    "0,0": [1, 1, 1, 1, 1],
    "2": [0] * 5,
    "0,0,0": [4, 3, 3, 3, 3],
    "0,2": [2, 2, 1, 1, 1],
    "1,1": [0] * 5,
    "0,1,1": [12, 9, 4, 4, 4],
    "0,0,1,1": [173, 90, 35, 35, 29],
    "0,1,3": [138, 95, 32, 5, 5],
}


def classify(column):
    """Recover derivative orders and connectivity without the producer's labels."""
    head, count, *rest = column.split()
    require(head == "column", "expected a column")
    parts, orders, names = [], [], []
    for _ in range(int(count)):
        size = int(rest[0])
        slots, rest = rest[1:size+1], rest[size+1:]
        names.extend(slots)
        orders.append(size - 4)
        group, separate = set(slots), []
        for component in parts:
            if group.isdisjoint(component):
                separate.append(component)
            else:
                group.update(component)
        parts = separate + [group]
    require(not rest and set(Counter(names).values()) == {2}, "invalid contraction")
    return ",".join(map(str, sorted(orders))), len(parts) == 1


def check_matrix(path, d):
    """Independent dense column elimination on the samples, with row swaps."""
    header, _, *rows = path.read_text().splitlines()
    m = int(header.split()[1])
    matrix = [list(map(int, row.split()[2:])) for row in rows]
    require(len(matrix) == d and all(len(row) == d for row in matrix), "not a square matrix")
    for j in range(d):
        i = next((k for k in range(j, d) if matrix[k][j]), None)
        require(i is not None, f"dependent free column {j}")
        matrix[j], matrix[i] = matrix[i], matrix[j]
        inverse = pow(matrix[j][j], -1, m)
        pivot = [(x*inverse) % m for x in matrix[j]]
        for k in range(j+1, d):
            factor = matrix[k][j]
            matrix[k] = [(x-factor*y) % m for x, y in zip(matrix[k], pivot)]


def replay(example, checker, root, case, closure, flag="--four"):
    files = [root / name for name in ("sources", "equations", "proof")]
    samples = [root / "samples"] if flag == "--metrics" else []
    for command in ([example, case, root, *([flag] if flag else [])], [checker, *files, *samples]):
        p = run(command, capture_output=True, text=True, timeout=600)
        require(p.returncode == 0 and not p.stderr, f"replay {case} {p.stderr!r}")
    rows = files[0].read_text().splitlines()
    _, n, k = rows[0].split()
    n, k = int(n), int(k)
    require(k == (4 if flag in ("--four", "--metrics") else 3), "wrong number of stages")
    labels = [classify(row) for row in rows[1:n+1]]
    require({c for c, _ in labels} == set(closure), "unexpected commutator closure")
    totals = [Counter() for _ in range(k+1)]
    report = p.stdout.splitlines()
    if samples:
        d = sum(CONNECTED[c][-1] + PRODUCTS[c][-1] for c in closure)
        require(report.pop() == f"sample rank {d} modulus {2**61-1}", "wrong evaluation rank")
        check_matrix(samples[0], d)
    count = sum(int(s.split()[1]) for s in rows if s.startswith("stage "))
    require(report[0] == f"verified {n} columns {count} rows" and len(report) == 2*k+3,
            f"invalid replay report {report[0]}")
    for i, numbers in enumerate(totals):
        tag, *items = report[2*i+2].split()
        pivots = set(map(int, items))
        require(tag == "pivots" and sorted(pivots) == list(map(int, items))
                and pivots <= set(range(n)), "invalid pivot list")
        require(report[2*i+1] == f"rank {len(pivots)} dimension {n-len(pivots)}",
                "rank and free count disagree")
        numbers.update(v for j, v in enumerate(labels) if j not in pivots)
    for c in closure:
        for connected, expected in [(True, CONNECTED[c]), (False, PRODUCTS[c] if flag else [0]*5)]:
            found = [t[c, connected] for t in totals]
            require(found == expected[:k+1], f"{c} connected={connected} got {found}")
    return files, labels


def commutator_terms(src):
    """Expand at the level of named slots before looking up any columns."""
    expressions = []
    for row in src.read_text().splitlines():
        if not row.startswith("commute "):
            continue
        i, position, count, *rest = map(int, row.split()[1:])
        factors = []
        for _ in range(count):
            n = rest.pop(0)
            factors.append(rest[:n])
            rest = rest[n:]
        tensor = factors.pop(i)
        require(not rest and position == 0 and len(tensor) == 6, "expected second derivative")
        e, f = tensor[-2:]
        other = tensor[:-2] + [f, e]
        leading = [(1, [tensor, *factors]), (-1, [other, *factors])]
        correction = []
        fresh = max(tensor + sum(factors, [])) + 1
        for slot, old in enumerate(tensor[:4]):
            base = tensor[:4]
            base[slot] = fresh
            correction.append((1, [base, [e, f, old, fresh], *factors]))
        expressions.extend([leading + correction, leading])
    return expressions


def raw_queries(path, expressions):
    """Alter factor order, all dummy names, pair order and one skew pair.
    Split each coefficient over two identical occurrences to test collection.
    """
    lines = [line("covariant-queries-v1", len(expressions))]
    for terms in expressions:
        lines.append(line("query", 2*len(terms)))
        for sign, factors in terms:
            entries = []
            for j, t in enumerate(factors[::-1]):
                a, b, c, d, *tail = t
                renamed = [d, c, a, b, *tail] if j == 0 else [c, d, a, b, *tail]
                entries.extend([len(t), *(15-i for i in renamed)])
            lines.extend([line(f"{-sign}/2", len(factors), *entries)] * 2)
    path.write_text("".join(lines))


def queries(commands, checker, files, labels):
    """Dropping the R^3 tails gives plausible but inequivalent commutators."""
    native, lean = commands
    src, system, proof = files
    vectors, answers = src.parent / "vectors", src.parent / "answers"
    commutators = system.read_text().split("\nstage\n")[2].splitlines()
    rows = []
    for row in commutators:
        _, length, *pairs = row.split()
        retained = [(i, q) for i, q in zip(pairs[::2], pairs[1::2])
                    if labels[int(i)][0] == "0,2"]
        require(0 < len(retained) < int(length), "expected cross-case terms")
        rows.extend([line("vector", length, *pairs),
                     line("vector", len(retained), *(v for pair in retained for v in pair))])
    require(len(rows) == 6, "expected three mixed commutators")
    vectors.write_text(line("linear-vectors-v1", len(labels), len(rows)) + "".join(rows))
    raw = src.parent / "raw"
    expressions = commutator_terms(src)
    raw_queries(raw, expressions)
    projected = checked(checker, "project", src, raw)
    require(projected.split() == vectors.read_bytes().split(),
            f"slot expansion disagrees with equations {projected!r}")
    answers.write_bytes(checked(native, "compare", system, vectors))
    kinds = [s.split()[0] for s in answers.read_text().splitlines()[1:]]
    require(kinds == ["equal", "different"] * 3, "commutator did not need its tail")
    for cmd in commands:
        require(checked(cmd, "check-answer", system, vectors, answers)
                == b"verified 3 equal 3 different\n", "bad commutator answers")
    rust = checked(native, "reduce", system, vectors)
    require(rust.split() == checked(lean, "reduce", system, proof, vectors).split(),
            "unequal normal forms")
    fixture = Path(__file__).resolve().parents[1] / "examples" / "covariant.queries"
    require(checked(checker, "reduce", *files, fixture).splitlines()[1:] ==
            [b"vector 0", b"vector 2 4 1 5 1"], "worked commutator example")
    require(checked(checker, "reduce", *files, raw).split() == rust.split(),
            "unequal normal forms for raw words")
    require(checked(checker, "check-answer", src, system, raw, answers)
            == b"verified 3 equal 3 different\n", "failed to transport signed queries")
    raw_queries(raw, expressions[::-1])
    invalid(checker, "check-answer", src, system, raw, answers)
    raw_queries(raw, [[], [(1, [[0, 0, 1, 1]])]])
    require(checked(checker, "project", src, raw).splitlines()[1:] == [b"vector 0"] * 2,
            "empty sum and odd stabiliser")
    raw_queries(raw, [[(1, [[0, 1, 0, 1]])]])
    invalid(checker, "project", src, raw)  # nonzero orbit outside this case
    # Swap a complete query and its truncation without changing the witnesses.
    vectors.write_text(line("linear-vectors-v1", len(labels), len(rows)) + "".join(reversed(rows)))
    for cmd in commands:
        invalid(cmd, "check-answer", system, vectors, answers)


def mutations(checker, files):
    src, equations, proof = [f.read_text() for f in files]
    lines = src.splitlines()
    def first(text, tag):
        return next(s for s in text.splitlines() if s.startswith(tag))

    bianchi = first(src, "bianchi 1 1 ").split()
    other = bianchi.copy()
    other[2] = str(1 - int(other[2]))
    formula = first(equations, "row ").split()
    altered = formula.copy()
    altered[3] = str(-int(formula[3]))
    rule = first(proof, "rule ").split()
    edits = [
        (0, lines[2], lines[1]),                      # duplicate column
        (0, lines[1], lines[1] + " 9"),              # leftover data
        (0, "cyclic ", "cyclic 99 "),                # factor out of bounds
        (0, "cyclic ", "bianchi "),                  # wrong stage
        (0, " ".join(bianchi), " ".join(other)),      # legal pair, different identity
        (0, "commute 1 0 ", "commute 1 2 "),         # no adjacent slots here
        (0, "dimension 4 ", "dimension 5 "),
        (0, " 14 ", " 15 "),                        # broken mark multiplicities
        (0, first(src, "cyclic ") + "\n", ""),       # missing row
        (1, " ".join(formula), " ".join(altered)),   # different coefficient
        (2, " ".join(rule), " ".join(rule[:-1] + ["0"])),
    ]
    for i, old, new in edits:
        text = files[i].read_text()
        changed = text.replace(old, new, 1)
        require(text != changed, "ineffective mutation")
        files[i].write_text(changed)
        invalid(checker, *files)
        files[i].write_text(text)
    samples = files[0].parent / "samples"
    original = samples.read_text()
    header, ids, first_row, second_row, *_ = original.splitlines()
    reordered = ids.split()
    reordered[1], reordered[2] = reordered[2], reordered[1]
    singular = " ".join(second_row.split()[:2] + first_row.split()[2:])
    for old, new in [(ids, " ".join(reordered)), (header, header + " extra"),
                     (second_row, singular), (first_row, first_row.replace("100 ", "110 ", 1))]:
        changed = original.replace(old, new, 1)
        require(changed != original, "ineffective sample mutation")
        samples.write_text(changed)
        invalid(checker, *files, samples)
    samples.write_text(original)
    return len(edits) + 4


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("example", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--full", action="store_true", help="also replay the {0,1,3} hierarchy")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        tools = args.example, args.checker, Path(tmp)
        replay(*tools, "2", ["2", "0,0"])
        replay(*tools, "1,1", ["1,1"])
        replay(*tools, "0,1,1", ["0,1,1"])
        for flag in ("", "--products", "--metrics"):
            files, labels = replay(*tools, "0,2", ["0,2", "0,0,0"], flag)
        queries((args.example.parent.parent / "canon-linear",
                 args.checker.with_name("canon-linear-check")), args.checker, files, labels)
        count = mutations(args.checker, files)
        if args.full:
            replay(*tools, "0,1,3", ["0,1,3", "0,0,1,1"], "--metrics")
    print(f"covariant replay passed {7 if args.full else 6} hierarchies, "
          f"6 commutator queries, {count} rejected mutations")


if __name__ == "__main__":
    main()
