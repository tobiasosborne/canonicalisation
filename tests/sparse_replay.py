"""Differential replay on the two signed orders, plus hostile witness edits."""
import argparse
import contextlib
import csv
import io
from math import factorial
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "benches"))
from frontier import emit, public, synthetic  # noqa: E402
from tensor_cases import Tensor  # noqa: E402

# The move group of a pinned large contraction has tens of thousands of digits.
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def presentation(word, degree):
    assert sorted(word) == list(range(len(word)))
    owner = [0] * len(word)
    for i, x in enumerate(word):
        owner[x] = i // degree
    return [[owner[x ^ 1] for x in word[i:i + degree]] for i in range(0, len(word), degree)]


def map_sign(source, target, kinds, values, alternating):
    sign, *tokens = values
    p = list(map(int, tokens))
    assert sorted(p) == list(range(len(kinds)))
    odd = False
    for v, row in enumerate(source):
        assert kinds[v] == kinds[p[v]]
        dest = target[p[v]]
        assert len(set(dest)) == len(row)
        local = [dest.index(p[u]) for u in row]
        odd ^= sum(y > z for i, y in enumerate(local) for z in local[i + 1:]) % 2 == 1
    assert sign == ("-" if alternating and odd else "+")
    return sign


def validate_witness(file, text, answer, degree, alternating):
    lines = text.splitlines()
    header, sign, word, image, gens, *maps = lines
    assert header == "sparse-tensor-v1" and sign == "sign " + answer[0]
    assert [int(x) for x in word.split()[1:]] == [len(answer[4]), *answer[4]]
    n = len(answer[3])
    source_rows = [list(map(int, row.split())) for row in file.read_text().splitlines()[-n:]]
    kinds = [row[0] for row in source_rows]
    assert kinds == answer[3] and gens == f"generators {len(maps)}"
    source = presentation([x for row in source_rows for x in row[1:]], degree)
    target = presentation(answer[4], degree)
    assert image.split()[:2] == ["image", str(n)]
    trans = map_sign(source, target, kinds, image.split()[2:], alternating)
    signs = []
    for line in maps:
        tag, bit, *values = line.split()
        if tag == "move":
            k, *where = map(int, values)
            assert len(where) == 2*k
            values = list(range(n))
            for x, y in zip(where[::2], where[1::2]):
                values[x] = y
        else:
            assert tag == "gen"
        signs.append(map_sign(source, source, kinds, [bit, *values], alternating))
    assert answer[0] == ("0" if "-" in signs else trans)


def solve(program, checker, file, degree, alternating):
    raw = subprocess.check_output([program, "--answer", file], text=True, timeout=120)
    sign, order, stabiliser, n, *tokens = raw.split()
    kinds = list(map(int, tokens[:int(n)]))
    size, *word = map(int, tokens[int(n):])
    assert size == len(word) == degree * len(kinds)
    answer = sign, int(order), int(stabiliser), kinds, word
    proof = file.with_suffix(".witness")
    text = subprocess.check_output([program, "--witness", file], text=True, timeout=120)
    proof.write_text(text)
    validate_witness(file, text, answer, degree, alternating)
    result = subprocess.check_output([checker, file, proof], text=True, timeout=120)
    assertion = "zero" if sign == "0" else "transport " + sign
    assert result.startswith(f"verified {assertion}, ")
    noun = "map" if answer[2] == 1 else "maps"
    assert result.rstrip().endswith(f"at least {answer[2]} vertex {noun}"), result
    return answer


def compact(graph, d, alt):
    """The two-generator presentation of Graph::tensor for ranks at least three."""
    assert d >= 3
    transposition = (1, 0, *range(2, d))
    rotation = (*range(1, d), 0)
    return graph.tensor(Tensor(d, ((alt, transposition), (alt and d % 2 == 0, rotation))))


def vectors(program, checker, out):
    """The small worked example in docs/sparse.md has one positive vertex map."""
    file = out / "vectors.tensor"
    file.write_text("""tensor-v1
types 1
+ 1
kinds 2
commuting + 1 0 0
commuting + 1 0 0
names 0
factors 2
0 1
1 0
""")
    solve(program, checker, file, 1, False)
    proof = file.with_suffix(".witness")
    original = proof.read_text()
    assert original == """sparse-tensor-v1
sign +
word 2 0 1
image 2 + 0 1
generators 0
"""
    proof.write_text(original.replace("+", "-"))
    bad = subprocess.run([checker, file, proof], text=True, capture_output=True, timeout=10)
    assert bad.returncode == 1 and not bad.stdout


def mutations(checker, file):
    proof = file.with_suffix(".witness")
    lines = proof.read_text().splitlines()
    assert lines[1] == "sign 0" and lines[4].startswith("generators ")

    def change(i, j, f):
        copy = list(lines)
        row = copy[i].split()
        row[j] = f(row[j])
        copy[i] = " ".join(row)
        return copy

    def toggle(s):
        return "+" if s == "-" else "-"

    def exchange(i, j):
        copy = list(lines)
        row = copy[i].split()
        row[j], row[j+1] = row[j+1], row[j]
        copy[i] = " ".join(row)
        return copy

    corruptions = [
        lines + ["trailing"],
        lines[:-1],
        change(1, 1, lambda _: "+"),
        change(2, 2, lambda _: "999"),
        change(3, 2, toggle),
        change(3, 3, lambda _: lines[3].split()[4]),
        change(5, 1, toggle),
        change(5, 2, lambda _: "99"),
        # Keep the word a permutation, but introduce an unreported odd
        # local transposition. A zero still needs the claimed route sign.
        exchange(2, 2),
        # Valid permutations in both map encodings. Petersen has no twin
        # vertices, so a lone transposition cannot preserve adjacency.
        exchange(3, 3),
        lines[:5] + ["move + 2 0 1 1 0"] + lines[6:],
        lines[:4] + ["generators 0"],
        lines[:5] + ["move - 2 0 1 0 2"] + lines[6:],
        lines[:5] + ["move - 2 0 0 1 0"] + lines[6:],
        lines[:5] + ["move - 2 1 0 0 1"] + lines[6:],
    ]
    altered = file.with_suffix(".bad")
    for rows in corruptions:
        altered.write_text("\n".join(rows) + "\n")
        bad = subprocess.run([checker, file, altered], text=True, capture_output=True, timeout=10)
        assert bad.returncode == 1 and not bad.stdout and "canon-sparse-check:" in bad.stderr
    # Change what was allowed at the source, without changing the witness.
    for source in [file.read_text().replace("+ 15\n", "- 15\n"),
                   file.read_text().replace("\n- ", "\n+ ")]:
        altered.write_text(source)
        bad = subprocess.run([checker, altered, proof], text=True, capture_output=True, timeout=10)
        assert bad.returncode == 1 and not bad.stdout
    return len(corruptions) + 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--public", action="store_true")
    parser.add_argument("--cache", type=Path, default=ROOT / "target/frontier")
    args = parser.parse_args()
    with (ROOT / "docs/data/frontier.csv").open() as source:
        expected = {r["case"]: r for r in csv.DictReader(source)}
    graphs = list(synthetic())
    if args.public:
        graphs.extend(public(args.cache, False))
    with tempfile.TemporaryDirectory() as output:
        out = Path(output)
        for g in graphs:
            row = expected[g.name]
            with contextlib.redirect_stdout(io.StringIO()):
                emit(out, g, 617)
            n, m, d = (int(row[k]) for k in ("vertices", "edges", "rank"))
            expected_order = factorial(m) * 2**m * factorial(d)**n
            for c in set(g.colours):
                expected_order *= factorial(g.colours.count(c))
            for mode in ("symmetric", "alternating"):
                key = g.name + "-" + mode
                alt = mode == "alternating"
                a, b = [solve(args.producer, args.checker, out / f"{key}{suffix}.tensor", d, alt)
                        for suffix in ("", "-moved")]
                file = out / f"{key}-compact.tensor"
                file.write_text(compact(g, d, alt).document())
                assert solve(args.producer, args.checker, file, d, alt) == a, key
                assert a[1:] == b[1:], key
                assert a[1] == expected_order and a[2] == int(row["order"]), key
                assert (a[0] == "0") == (alt and row["alternating_zero"] == "1"), key
                assert b[0] == ({"+": "-", "-": "+", "0": "0"}[a[0]] if alt else "+"), key
            print(f"{g.name} passed both slot characters and three presentations", flush=True)
        riemann = out / "curvature-13-riemann.tensor"
        bad = subprocess.run([args.producer, "--answer", riemann], capture_output=True, timeout=10)
        assert bad.returncode == 1 and not bad.stdout
        vectors(args.producer, args.checker, out)
        count = mutations(args.checker, out / "petersen-alternating.tensor") + 1
        # Dropping valid generators need not destroy a checked path. It
        # must destroy the full lower bound on this nontrivial group.
        file = out / "tetrahedron-alternating.tensor"
        proof = file.with_suffix(".witness")
        rows = proof.read_text().splitlines()[:4] + ["generators 0"]
        proof.write_text("\n".join(rows) + "\n")
        partial = subprocess.check_output([args.checker, file, proof], text=True, timeout=10)
        assert partial.rstrip().endswith("at least 1 vertex map")
        print(f"Checked {6*len(graphs)+1} signed results and rejected {count} corruptions.")


if __name__ == "__main__":
    main()
