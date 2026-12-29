"""Independent graph orders, cancellation predictions and relabelling tests."""

import csv
from math import factorial
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "benches"))
from frontier import Graph, emit, parse, synthetic  # noqa: E402
from frontier_reference import alternating, permutation  # noqa: E402
from tensor_cases import RIEMANN, full  # noqa: E402


def answer(program, path):
    raw = subprocess.check_output([program, "--answer", path, "100000"], timeout=60)
    sign, order, stabiliser, count, *rest = raw.decode("ascii").split()
    if sign not in ["+", "-", "0"]:
        raise ValueError(f"{path}: invalid sign")
    types = list(map(int, rest[:int(count)]))
    size, *word = map(int, rest[int(count):])
    if sorted(word) != list(range(size)):
        raise ValueError(f"{path}: invalid canonical labelling")
    return sign, int(order), int(stabiliser), types, word


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(f"accepted malformed input: {args}")


def main(program):
    with (ROOT / "docs/data/frontier.csv").open(newline="", encoding="ascii") as source:
        expected = {r["case"]: r for r in csv.DictReader(source)}
    reject(parse, "empty", "p edge 0 0\n")
    reject(parse, "bad pair", "p edge 2 1\ne 1 1\n")
    reject(parse, "missing", "p edge 2 2\ne 1 2\n")
    reject(parse, "duplicate", "p edge 2 2\ne 1 2\ne 2 1\n")
    reject(parse, "disconnected", "p edge 4 2\ne 1 2\ne 3 4\n")
    reject(permutation, 3, "(1 2)(0 2)")
    tiny = Graph("arrow", (1, 2), ((0, 1),))
    reject(alternating, tiny, tiny.adjacency(), [1, 0])
    tested = 0
    with tempfile.TemporaryDirectory() as output:
        out = Path(output)
        for g in synthetic():
            assert parse(g.name, g.dimacs()) == g
            row = expected[g.name]
            n, m = len(g.colours), len(g.edges)
            d = len(g.adjacency()[0])
            assert (n, d, m) == tuple(int(row[x]) for x in ["vertices", "rank", "edges"])
            emit(out, g, 617)
            modes = ["symmetric", "alternating"]
            if g.name == "curvature-13":
                modes.append("riemann")
            for mode in modes:
                moves = RIEMANN if mode == "riemann" else full(d, mode == "alternating")
                case = g.tensor(moves)
                expected_order = factorial(m) * 2**m * (8 if moves == RIEMANN else factorial(d))**n
                for _, count in case.groups:
                    expected_order *= factorial(count)
                stem = f"{g.name}-{mode}"
                x, y = [answer(program, out / f"{stem}{suffix}.tensor") for suffix in ("", "-moved")]
                assert x[1:] == y[1:], stem
                assert x[1] == expected_order, stem
                assert x[3] == [kind for kind, _ in case.rows()] and len(x[4]) == 2*m
                if mode == "riemann":
                    # The slot group is a proper subgroup. Full graph
                    # symmetries need not be allowed for this mode.
                    negative = case.rewrite(random.Random(617))[1]
                    assert int(row["order"]) % x[2] == 0
                else:
                    negative = mode == "alternating"
                    assert x[2] == int(row["order"]), stem
                    assert (x[0] == "0") == (negative and bool(int(row["alternating_zero"]))), stem
                assert y[0] == ({"+": "-", "-": "+", "0": "0"}[x[0]] if negative else x[0]), stem
                tested += 1
    print(f"Checked {tested} graph contractions in two notations each.")


if __name__ == "__main__":
    main(sys.argv[1])
