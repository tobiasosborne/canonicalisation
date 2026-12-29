"""Compare actual permutation subgroups, transports and alternating signs.

Only the optional --public projective planes need SymPy. --traces compares
with the saved output from benches/frontier_reference.py. This tests that
the two *subgroups of the original symmetric group* are equal. The claim
that this is the full group still depends on the reference calculation.
"""

import argparse
import csv
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "benches"))
from frontier import Graph, public, synthetic  # noqa: E402
from frontier_reference import alternating, traces_generators, translation_order  # noqa: E402


def permute(g, p):
    n = len(g.colours)
    if sorted(p) != list(range(n)):
        raise ValueError("invalid graph transporter")
    colours = [0] * n
    for i, j in enumerate(p):
        colours[j] = g.colours[i]
    edges = [tuple(sorted((p[i], p[j]))) for i, j in g.edges]
    return Graph(g.name, tuple(colours), tuple(sorted(edges)))


def order(g, generators, limit):
    if g.name.startswith("cfi-"):
        return translation_order(len(g.colours), generators)
    if g.name.startswith("pp-"):
        from sympy.combinatorics import Permutation, PermutationGroup
        return int(PermutationGroup([Permutation(p) for p in generators]).order())
    # Tiny cases. Exhaust closure without calling a group library.
    todo = [tuple(range(len(g.colours)))]
    seen = set(todo)
    for p in todo:
        for q in generators:
            r = tuple(q[i] for i in p)
            if r not in seen:
                if len(seen) == limit:
                    raise ValueError("group larger than the expected order")
                seen.add(r)
                todo.append(r)
    return len(seen)


def parse(text, g, expected):
    def numbers(line, label):
        tag, *values = line.split()
        if tag != label:
            raise ValueError(f"expected {label}")
        return list(map(int, values))

    version, group, transport, count, *rest = text.splitlines()
    if version != "sparse-graph-v1" or numbers(group, "order") != [expected]:
        raise ValueError("bad version or different order")
    n, *image = numbers(transport, "image")
    if n != len(g.colours) or numbers(count, "generators") != [len(rest)]:
        raise ValueError("wrong number of vertices or generators")
    return permute(g, image), [numbers(line, "gen") for line in rest]


def check_group(g, generators, size, odd):
    adj = g.adjacency()
    signs = [alternating(g, adj, p) for p in generators]
    if any(signs) != odd or order(g, generators, size) != size:
        raise ValueError(f"wrong generated group or sign on {g.name}")


def run(args, g, expected, path):
    rng = random.Random(f"canonicalisation/frontier/1/{g.name}")
    size = int(expected["order"])
    odd = bool(int(expected["alternating_zero"]))
    n = len(g.colours)
    labels = list(range(n))
    if args.traces:
        saved = (args.cache / (g.name + ".traces")).read_text(encoding="ascii")
        reference, _ = traces_generators(g, saved)
        check_group(g, reference, size, odd)
    canonical = None
    for i in range(1 + args.relabels):
        if i:
            rng.shuffle(labels)
        moved = permute(g, labels)
        edges = list(moved.edges)
        rng.shuffle(edges)
        edges = tuple(e if rng.getrandbits(1) else e[::-1] for e in edges)
        path.write_text(Graph(g.name, moved.colours, edges).dimacs(), encoding="ascii")
        text = subprocess.check_output([args.binary, "--graph", path], timeout=180, text=True)
        representative, generators = parse(text, moved, size)
        if canonical is None:
            canonical = representative
        elif representative != canonical:
            raise ValueError(f"different representative for {g.name}, relabelling {i}")
        # Conjugate the returned permutations back onto the original numbered vertices.
        inverse = [0] * n
        for v, w in enumerate(labels):
            inverse[w] = v
        original = []
        for p in generators:
            if sorted(p) != list(range(n)):
                raise ValueError("invalid generator")
            original.append([inverse[p[w]] for w in labels])
        check_group(g, original, size, odd)
        if not i and not args.traces:
            reference = original
        # Both subgroups have known size. Their join has that size exactly
        # when both groups coincide, regardless of the generators chosen.
        if order(g, original + reference, size) != size:
            raise ValueError(f"different permutation subgroup for {g.name}")
    print(f"{g.name}: order {size}, alternating zero {int(odd)}, "
          f"{args.relabels + 1} labellings", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--public", action="store_true")
    parser.add_argument("--traces", action="store_true", help="compare saved .traces generators")
    parser.add_argument("--cache", type=Path, default=ROOT / "target/frontier")
    parser.add_argument("--relabels", type=int, default=2)
    args = parser.parse_args()
    if args.relabels < 1:
        parser.error("at least one relabelling is needed")
    with (ROOT / "docs/data/frontier.csv").open(newline="", encoding="ascii") as source:
        expected = {r["case"]: r for r in csv.DictReader(source)}
    graphs = list(synthetic())
    if args.public:
        graphs.extend(public(args.cache, False))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "input.dimacs"
        for g in graphs:
            run(args, g, expected[g.name], path)


if __name__ == "__main__":
    main()
