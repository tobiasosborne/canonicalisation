#!/usr/bin/env python3
"""Check coloured graph generators and derive alternating tensor predictions.

Use Traces via dreadnaut. For exact orders of enormous groups, avoid reading
the rounded decimal formatter. Verify the elementary abelian action on the
CFI examples directly, and use SymPy on other permutation groups.
Completeness of the generator set still relies on Traces.
"""
import argparse
import csv
from decimal import Decimal
from pathlib import Path
import re
import subprocess
import sys

from frontier import parse, synthetic, SAMPLES


def dreadnaut(graph):
    adj = graph.adjacency()
    cells = {}
    for vertex, colour in enumerate(graph.colours):
        cells.setdefault(colour, []).append(str(vertex))
    partition = " | ".join(" ".join(cells[c]) for c in sorted(cells))
    rows = [f"At n={len(adj)} g"]
    for i, neighbours in enumerate(adj):
        rows.append(f"{i}: " + " ".join(str(j) for j in sorted(neighbours) if i < j))
    rows.append(f".\nf=[{partition}]\nl=1000000 -m c x\nq\n")
    return "\n".join(rows)


def permutation(n, cycles):
    image = list(range(n))
    if not re.fullmatch(r"(?:\([0-9 ]+\))+", cycles):
        raise ValueError(f"unrecognised cycle notation {cycles[:80]!r}")
    used = set()
    for c in re.findall(r"\(([^)]+)\)", cycles):
        points = list(map(int, c.split()))
        for i, j in zip(points, points[1:] + points[:1]):
            if i in used or not 0 <= i < n:
                raise ValueError("invalid permutation")
            used.add(i)
            image[i] = j
    return image


def parity(p):
    """Sign bit by traversing disjoint cycles."""
    seen, answer = set(), False
    for i in range(len(p)):
        if i not in seen:
            seen.add(i)
            while p[i] not in seen:
                answer = not answer
                i = p[i]
                seen.add(i)
    return answer


def alternating(graph, adj, p):
    """Compute the sign both vertex by vertex and on the whole flag set."""
    if sorted(p) != list(range(len(adj))):
        raise ValueError("expected a permutation")
    sign = False
    for u, neighbours in enumerate(adj):
        if graph.colours[u] != graph.colours[p[u]] or {p[v] for v in neighbours} != adj[p[u]]:
            raise ValueError("generator does not preserve the graph and its colours")
        order = [p[v] for v in sorted(neighbours)]
        sign ^= sum(v > w for i, v in enumerate(order) for w in order[i + 1:]) % 2 == 1
    # In vertex order, permuting whole blocks contributes sgn(p)^rank.
    # In edge order, swapping whole pairs is even. Each reversal is odd.
    flips = sum((u < v) != (p[u] < p[v]) for u, v in graph.edges)
    if (flips + len(adj[0]) * parity(p)) % 2 != sign:
        raise ValueError("inconsistent action on incidences")
    return sign


def translation_order(n, generators):
    """Prove each generator acts as an XOR on each vertex orbit, then row-reduce.

    On success this is faithful. A permutation moving no vertex is the identity.
    No assertion about a particular labelling or the CFI construction is needed.
    """
    rows = [0] * len(generators)
    remaining = set(range(n))
    while remaining:
        start = min(remaining)
        orbit = [start]
        remaining.remove(start)
        for i in orbit:
            for p in generators:
                if p[i] in remaining:
                    remaining.remove(p[i])
                    orbit.append(p[i])
        if len(orbit) not in (1, 2, 4):
            raise ValueError("unexpected orbit size")
        for i, p in enumerate(generators):
            delta = orbit.index(p[start])
            if any(p[u] != orbit[j ^ delta] for j, u in enumerate(orbit)):
                raise ValueError("not a translation action")
            rows[i] = (rows[i] << 2) | delta
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return 2 ** len(pivots)


def traces_generators(g, text):
    pattern = r"grpsize=([.e+\d]+); (\d+) gens?;"
    match = re.search(pattern, text)
    if not match:
        raise ValueError(f"no Traces result for {g.name}: {text[-400:]}")
    generators = [permutation(len(g.colours), m) for m in
                  re.findall(r"^Gen(?:\([A-Z]\))? #\d+: (.*)$", text, re.M)]
    if len(generators) != int(match[2]):
        raise ValueError(f"generator count mismatch in {g.name}")
    return generators, Decimal(match[1])


def evaluate(g, text):
    from sympy.combinatorics import Permutation, PermutationGroup
    generators, printed = traces_generators(g, text)
    adj = g.adjacency()
    odd = [alternating(g, adj, p) for p in generators]
    if g.name.startswith("cfi-"):
        order = translation_order(len(adj), generators)
    else:
        group = PermutationGroup([Permutation(p) for p in generators])
        order = int(group.order())
    if Decimal(order).quantize(printed) != printed:
        raise ValueError(f"reported order {printed} inconsistent with {order}")
    return len(g.colours), len(adj[0]), len(g.edges), order, int(any(odd))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("target/frontier"))
    parser.add_argument("--public", action="store_true")
    parser.add_argument("--dreadnaut", default="dreadnaut")
    parser.add_argument("--read", action="store_true", help="reuse saved .traces files")
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "vertices", "rank", "edges", "order", "alternating_zero"])
    names = [g.name for g in synthetic()] + (list(SAMPLES) if args.public else [])
    for name in names:
        graph = parse(name, (args.out / (name + ".dimacs")).read_text(encoding="ascii"))
        path = args.out / (name + ".traces")
        if not args.read:
            trace = subprocess.run([args.dreadnaut], input=dreadnaut(graph), capture_output=True,
                                   text=True, timeout=900, check=True)
            if trace.stderr.strip():
                raise RuntimeError(trace.stderr[:400])
            path.write_text(trace.stdout, encoding="ascii")
        writer.writerow([name, *evaluate(graph, path.read_text(encoding="ascii"))])
        sys.stdout.flush()


if __name__ == "__main__":
    main()
