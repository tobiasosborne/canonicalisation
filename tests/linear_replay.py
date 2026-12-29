"""Cross-check staged quotient certificates and query witnesses in Rust and Lean."""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from roundtrip import line, require, run


def checked(*command):
    result = run("linear replay", *command)
    require(result.returncode == 0 and not result.stderr,
            f"unexpected rejection {command!r} {result.stderr!r}")
    return result.stdout


def invalid(*command):
    result = run("malformed evidence", *command)
    require(result.returncode == 1 and not result.stdout and result.stderr,
            f"expected clean rejection, got {result!r}")


def sparse(tag, row):
    terms = [(i, q) for i, q in enumerate(row) if q]
    return line(tag, len(terms), *(v for pair in terms for v in pair))


def system(n, stages):
    return line("linear-v1", n, sum(map(len, stages)), len(stages)) + "".join(
        "".join(sparse("row", row) for row in stage) + "stage\n" for stage in stages)


def vectors(n, queries):
    return line("linear-vectors-v1", n, len(queries)) + "".join(
        sparse("vector", q) for q in queries)


def reference(n, stages, queries):
    """Substitute one fresh pivot into every image, without modular arithmetic."""
    images = [[Fraction(i == j) for j in range(n)] for i in range(n)]
    basis = set(range(n))
    ranks = []

    def reduce_row(row):
        return [sum(a*b for a, b in zip(row, col)) for col in zip(*images)]

    for stage in stages:
        for row in stage:
            r = reduce_row(row)
            if any(r):
                k = max(i for i, q in enumerate(r) if q)
                basis.remove(k)
                for image in images:
                    scale = image[k] / r[k]
                    for j in range(n):
                        image[j] -= scale * r[j]
        ranks.append(n - len(basis))
    return (line("verified", "rank", *ranks, "dimension", *(n-x for x in ranks)).encode(),
            "".join(line(i) for i in sorted(basis)).encode(), [reduce_row(q) for q in queries])


def replay(native, lean, root, n, stages, queries):
    sys, proof, vecs, ans = (root / s for s in ("sys", "proof", "vectors", "answer"))
    sys.write_text(system(n, stages))
    vecs.write_text(vectors(n, queries))
    proof.write_bytes(checked(native, "solve", sys))
    ans.write_bytes(checked(native, "compare", sys, vecs))
    ranks, basis, values = reference(n, stages, queries)
    equal = sum(not any(v) for v in values)
    verdict = line("verified", equal, "equal", len(values)-equal, "different").encode()
    for cmd in (native, lean):
        require(checked(cmd, "check", sys, proof) == ranks, f"wrong ranks on {stages}")
        require(checked(cmd, "check-answer", sys, vecs, ans) == verdict,
                f"wrong verdict on {sys.read_text()}")
        args = [sys] if cmd == native else [sys, proof]
        require(checked(cmd, "basis", *args).split() == basis.split(), "wrong basis")
        require(checked(cmd, "reduce", *args, vecs).split() == vectors(n, values).encode().split(),
                f"wrong normal forms on {stages}")
    return len(queries)


# The third equation is deliberately *not* used by the rank witness.
SYSTEM = """linear-v1 3 3 2
row 2 1 1 2 -2
stage
row 2 0 -3 1 1
row 2 0 3 2 -2
stage
"""
PROOF = """linear-proof-v1 2
stage 1
rule 2 1 1 2/4
stage 1
rule 1 1 0 3
modulus 9
pivots 2
0 2
1 1
"""
VECTORS = """linear-vectors-v1 3 3
vector 1 2 1
vector 2 0 3 2 -2
vector 0
"""
ANSWERS = """linear-answer-v1 3
different 3 0 2/3 1 2 2 1
equal 2 0 1 1 -1
equal 0
"""


def mutations(commands, root):
    files = [root / s for s in ("sys", "proof", "vectors", "answer")]
    sys, proof, vecs, ans = files
    originals = [SYSTEM, PROOF, VECTORS, ANSWERS]
    for f, text in zip(files, originals):
        f.write_text(text)
    for cmd in commands:
        require(checked(cmd, "check", sys, proof) == b"verified rank 1 2 dimension 2 1\n",
                "composite modulus with unit pivots")
        checked(cmd, "check-answer", sys, vecs, ans)
    edits = [
        (0, "0 3 2 -2", "0 4 2 -2"),          # omitted nonpivot relation
        (0, "3 3 2", "3 4 2"),                # wrong count
        (0, "3 3 2", "4294967295 3 2"),       # native column limit
        (0, "1 1 2 -2", "2 -2 1 1"),          # permuted entries
        (0, "1 1 2 -2", "1 1 1 -2"),          # duplicate index
        (0, "-3", "-0/3"), (0, "-3", "-3/0"), (0, "-3", "+3"),
        (0, "-3", "-0_3"), (0, "1 1 2", "1 1 3"),
        (1, "2/4", "1/3"),                    # wrong rule
        (1, "1 0 3", "1 1 3"),                # self reference
        (1, "modulus 9", "modulus 2"),        # first pivot not a unit
        (1, "modulus 9", "modulus 1"),
        (1, "modulus 9", "modulus 2147483648"),
        (1, "pivots 2", "pivots 1"),
        (1, "0 2\n1 1", "1 1\n0 2"),         # wrong stage
        (1, "0 2\n1 1", "0 2\n1 2"),         # repeated probe
        (1, "0 2\n1 1", "0 2\n0 1"),         # dependent selection
        (1, "0 2\n1 1", "0 2\n1 0"),         # nonunit 3 modulo 9
        (1, "0 2\n1 1", "0 2\n3 1"),
        (1, "1 1 0 3", "2 1 0 3"),            # duplicate pivot across stages
        (2, "2 1\nvector", "2 2\nvector"),
        (2, "v1 3 3", "v1 4 3"),
        (3, "0 2/3", "0 1/3"),                # misses one equation
        (3, "0 2/3 1 2 2 1", "0 4/3 1 4 2 2"),  # not normalised
        (3, "1 -1", "1 1"), (3, "1 -1", "5 -1"),
        (3, "equal 0", "different 0"),
    ]
    for i, old in enumerate(originals):
        edits.extend([(i, old, old + "x"), (i, old, old.rsplit(maxsplit=1)[0])])
    for i, find, replace in edits:
        bad = originals[i].replace(find, replace, 1)
        require(bad != originals[i], "ineffective mutation")
        files[i].write_text(bad)
        for cmd in commands:
            if i < 2:
                invalid(cmd, "check", sys, proof)
            else:
                invalid(cmd, "check-answer", sys, vecs, ans)
        files[i].write_text(originals[i])
    return len(edits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    rng = Random(19780108)
    count = cases = 0
    with TemporaryDirectory() as directory:
        root = Path(directory)
        tools = args.producer, args.checker
        changed = mutations(tools, root)

        def case(n, stages, queries):
            nonlocal count, cases
            count += replay(*tools, root, n, stages, queries)
            cases += 1

        case(0, [[], [[]], []], [[], []])
        case(2, [[]], [])
        big = 2**337 + 123
        case(3, [[(1, big, 0)], [], [(0, 1, big)]],
             [(1, 0, -big*big), (1, 0, 1), (Fraction(3, big), 0, 0)])
        # Every difference in {-1,0,1}^4 against every prefix of the same
        # presentation. The last equation is forced by the first three.
        base = [[(1, 1, 0, 1)], [(1, -2, 1, 0)], [(1, 1, 0, 0)], [(0, 0, 0, 1)]]
        for k in range(1, 5):
            case(4, base[:k], list(product([-1, 0, 1], repeat=4)))
        for _ in range(18):
            n = rng.randrange(1, 11)

            def row():
                return tuple(Fraction(rng.randrange(-4, 5), rng.randrange(1, 8))
                             if rng.randrange(2) else 0 for _ in range(n))

            stages = [[row() for _ in range(rng.randrange(6))]
                      for _ in range(rng.randrange(1, 5))]
            queries = [r for stage in stages for r in stage] + [row() for _ in range(13)]
            case(n, stages, queries)
    print(f"linear replay passed {cases} systems, {count} queries, {changed} rejected mutations")


if __name__ == "__main__":
    main()
