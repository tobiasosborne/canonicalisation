"""Independent unpruned refinement oracle, graph replay and hostile edits."""
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from sparse_tensor_coverage import check_tensors


ROOT = Path(__file__).resolve().parents[1]
FORK = """sparse-cover-v1
order 2
image 3 2 0 1
colours 0 0 0
row 1 2
row 1 2
row 2 0 1
trace 4 1 0 1 0
generators 1
gen 0 2 1
nodes 2
split 2 visit 1 copy 2 1 0
leaf
"""


def dimacs(colours, edges):
    return (f"p edge {len(colours)} {len(edges)}\n"
            + "".join(f"n {i+1} {c}\n" for i, c in enumerate(colours) if c)
            + "".join(f"e {i+1} {j+1}\n" for i, j in edges))


def relabel(colours, rows, image):
    n = len(colours)
    assert sorted(image) == list(range(n))
    out, adj = [0] * n, [[] for _ in range(n)]
    for i, v in enumerate(image):
        out[v] = colours[i]
        adj[v] = sorted(image[u] for u in rows[i])
    return out, adj


def unpruned(colours, rows):
    """Implement the specified order literally, with no pruning or tie reuse."""
    n = len(rows)

    def visit(names, chosen, trace):
        for _ in range(n):
            keys = [(names[i], len(row), sorted(names[v] for v in row))
                    for i, row in enumerate(rows)]
            ranked = sorted(keys)
            new = [ranked.index(k) for k in keys]
            trace = trace + [sum(a != b for a, b in zip(names, new))]
            if new == names:
                break
            names = new
        while len(chosen) < n:
            left = [v for v in range(n) if v not in chosen]
            low = min(names[v] for v in left)
            target = [v for v in left if names[v] == low]
            if len(target) == 1:
                chosen = chosen + target
            else:
                for v in target:
                    pin = [2 * a + int(i != v) for i, a in enumerate(names)]
                    yield from visit(pin, chosen + [v], trace)
                return
        image = [chosen.index(i) for i in range(n)]
        yield (trace, *relabel(colours, rows, image)), image

    return list(visit(colours, [], []))


def check_maps(colours, edges, data, image, order):
    """Ignore refinement. Enumerate all maps on the original coloured edge set."""
    n = len(colours)
    target = list(map(int, data[3].split()[1:]))
    rows = [list(map(int, line.split()[2:])) for line in data[4:4+n]]
    out = {(i, j) for i, row in enumerate(rows) for j in row if i < j}
    generators = [list(map(int, line.split()[1:])) for line in data if line.startswith("gen ")]
    generated = set()
    todo = [tuple(range(n))]
    while todo:
        p = todo.pop()
        if p not in generated:
            generated.add(p)
            todo.extend(tuple(g[i] for i in p) for g in generators)
    autos, transports = set(), set()
    original = set(edges)  # all cases use i < j
    for p in permutations(range(n)):
        moved = {(min(p[i], p[j]), max(p[i], p[j])) for i, j in edges}
        if moved == original and all(colours[i] == colours[j] for i, j in enumerate(p)):
            autos.add(p)
        if moved == out and all(colours[i] == target[j] for i, j in enumerate(p)):
            transports.add(p)
    assert generated == autos and order == len(autos)
    assert {tuple(image[i] for i in p) for p in generated} == transports


def run(args, ok=True):
    p = subprocess.run(args, text=True, capture_output=True, timeout=20)
    assert p.returncode == (0 if ok else 1), (args, p.stdout[:300], p.stderr)
    if not ok:
        assert not p.stdout, (args, p.stdout)
    return p


def check_small(producer, checker, graph, proof):
    rng = random.Random(632195)
    cases = []
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            cases.append(([0] * n, [e for j, e in enumerate(pairs) if mask >> j & 1]))
    for n in range(5, 8):
        pairs = list(combinations(range(n), 2))
        for _ in range(9):
            cases.append(([rng.randrange(3) for _ in range(n)],
                          [e for e in pairs if rng.randrange(3) == 0]))
    # At this regular root the first reached leaf loses. A later branch
    # really is rejected by a strict trace prefix.
    edges = [(0, 4), (0, 5), (0, 7), (1, 2), (1, 3), (1, 5),
             (2, 5), (2, 7), (3, 4), (3, 6), (4, 6), (6, 7)]
    cases.append(([0] * 8, edges))
    for colours, edges in cases:
        n = len(colours)
        rows = [[] for _ in range(n)]
        for u, v in edges:
            rows[u].append(v)
            rows[v].append(u)
        graph.write_text(dimacs(colours, edges))
        raw = run([producer, graph, "1000"]).stdout
        proof.write_text(raw)
        found = run([checker, graph, proof])
        data = raw.splitlines()
        image = list(map(int, data[2].split()[2:]))
        order = int(data[1].split()[1])
        check_maps(colours, edges, data, image, order)
        trace = list(map(int, data[4 + n].split()[2:]))
        leaves = unpruned(colours, rows)
        best = min(key for key, _ in leaves)
        assert best == (trace, *relabel(colours, rows, image))
        assert order == sum(key == best for key, _ in leaves)
        assert f"order {order}," in found.stdout
    assert "\ncut\n" in raw and leaves[0][0] != best
    # A perfectly legal image and actual representative with a *losing*
    # unpruned key. Neither an exact order nor genuine automorphisms help.
    (tr, cs, adj), image = leaves[0]
    lines = data[:2] + ["image 8 " + " ".join(map(str, image)),
                        "colours " + " ".join(map(str, cs))]
    lines.extend("row 3 " + " ".join(map(str, row)) for row in adj)
    lines += [f"trace {len(tr)} " + " ".join(map(str, tr))] + data[5 + n:]
    proof.write_text("\n".join(lines) + "\n")
    assert "invalid sparse coverage proof" in run([checker, graph, proof], False).stderr
    return len(cases)


def cfi_k4(twisted):
    """Cai, Fürer and Immerman's gadgets on K4, with an even or an odd number of twists."""
    lines = list(combinations(range(4), 2))
    ports = {(v, i, b): None for v in range(4) for i, e in enumerate(lines) if v in e for b in (0, 1)}
    ports = {key: j for j, key in enumerate(ports)}
    colours, edges = [0] * len(ports), []
    for v in range(4):
        near = [i for i, e in enumerate(lines) if v in e]
        for bits in product((0, 1), repeat=3):
            if sum(bits) % 2 == 0:
                edges += [(ports[v, i, b], len(colours)) for i, b in zip(near, bits)]
                colours.append(1)
    edges += [(ports[u, i, b], ports[v, i, b ^ (twisted and i == 0)])
              for i, (u, v) in enumerate(lines) for b in (0, 1)]
    return colours, edges


def check_unsplit(producer, checker, graph, proof):
    """Pairs that colour refinement cannot tell apart at the root. The orders are known."""
    def cycle(n, start=0):
        return [(start + i, start + (i + 1) % n) for i in range(n)]
    cells = list(combinations(range(16), 2))
    rook = [(a, b) for a, b in cells if a // 4 == b // 4 or a % 4 == b % 4]
    steps = {(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (3, 3)}
    shrikhande = [(a, b) for a, b in cells if ((b//4 - a//4) % 4, (b - a) % 4) in steps]
    petersen = cycle(5) + [(i, i+5) for i in range(5)] + [(5+i, 5 + (i+2) % 5) for i in range(5)]
    double = petersen + [(a+10, b+10) for a, b in petersen]
    prism = cycle(10) + cycle(10, 10) + [(i, i+10) for i in range(10)]
    rng = random.Random(918273)
    for pair in ((([0] * 6, cycle(6)), 12), (([0] * 6, cycle(3) + cycle(3, 3)), 72)), \
                ((([0] * 7, cycle(7)), 14), (([0] * 7, cycle(3) + cycle(4, 3)), 48)), \
                ((([0] * 16, rook), 1152), (([0] * 16, shrikhande), 192)), \
                ((([0] * 20, double), 28800), (([0] * 20, prism), 40)), \
                ((cfi_k4(False), 192), (cfi_k4(True), 192)):
        found = []
        for (colours, edges), order in pair:
            n, forms = len(colours), set()
            for _ in range(3):
                p = rng.sample(range(n), n)
                moved = [colours[p.index(v)] for v in range(n)]
                graph.write_text(dimacs(moved, [(p[a], p[b]) for a, b in edges]))
                raw = run([producer, graph, "1000"]).stdout
                proof.write_text(raw)
                assert f"order {order}," in run([checker, graph, proof]).stdout
                forms.add(tuple(raw.splitlines()[3:4+n]))
            assert len(forms) == 1, "representative depends on the numbering"
            found.append(forms.pop())
        assert found[0] != found[1]


def hostile(producer, checker, graph, proof):
    source = (ROOT / "examples/coverage-fork.dimacs").read_text()
    graph.write_text(source)
    raw = run([producer, graph, "2"]).stdout
    assert raw == FORK
    proof.write_text(raw)
    run([checker, graph, proof, "2"])
    for limit in ("0", "1"):
        assert "inconclusive" in run([producer, graph, limit], False).stderr
        assert "inconclusive" in run([checker, graph, proof, limit], False).stderr
    run([producer, graph, "-1"], False)
    run([checker, graph, proof, "+1"], False)
    # Even an isomorphic graph with identical colours, size and edge count
    # needs a different image and different generators in input coordinates.
    graph.write_text(source.replace("e 1 3", "e 2 3"))
    assert "invalid sparse coverage proof" in run([checker, graph, proof], False).stderr
    other = run([producer, graph, "2"]).stdout
    proof.write_text(other)
    run([checker, graph, proof])
    proof.write_text(raw)
    for bad in (source + "n 2 1\n", source.replace("e 1 3", "e 2 1"),
                source.replace("e 1 3", "e 3 3"),
                source.replace("e 1 3", "e 1 4"), source.replace("e 1 3", "e 0 3"),
                source.replace("3 2", "3 3"), source + "n 1 0\nn 1 0\n",
                source.replace("3 2", "999999999999999999999999 2"), "e 1 2\n", "p edge 3 0\n"):
        graph.write_text(bad)
        run([checker, graph, proof], False)
    graph.write_text("c same graph\r\np edge 3 2\r\ne 3 1\r\nn 1 0\r\ne 2 1\r\n")
    run([checker, graph, proof])
    # Truncate on either side of the syntax boundary, including an edited
    # count that parses but leaves the visit without its leaf.
    short = raw.removesuffix("leaf\n")
    for incomplete in ("", short, short.replace("nodes 2", "nodes 1")):
        proof.write_text(incomplete)
        assert "inconclusive" in run([checker, graph, proof], False).stderr
    # Visit both tied children. The second requires the submitted generator.
    direct = raw.replace("nodes 2", "nodes 3").replace("copy 2 1 0", "visit 2") + "leaf\n"
    proof.write_text(direct)
    run([checker, graph, proof])
    no_generator = direct.replace("generators 1\ngen 0 2 1", "generators 0")
    # Claim the trivial subgroup and count just the first leaf. All maps
    # and counts fit this lie, except that an equal trace cannot be cut.
    false_cut = no_generator.replace("order 2", "order 1").removesuffix("leaf\n") + "cut\n"
    for bad in (no_generator, false_cut):
        proof.write_text(bad)
        assert "invalid sparse coverage proof" in run([checker, graph, proof], False).stderr
    for old, new in (("order 2", "order 1"), ("order 2", "order 0"),
                     ("order 2", "order 3"), ("image 3 2 0 1", "image 3 2 0 0"),
                     ("image 3 2 0 1", "image 3 0 2 1"), ("colours 0", "colours 7"),
                     ("row 2 0 1", "row 2 1 0"), ("row 1 2", "row 1 1"),
                     ("trace 4 1", "trace 4 2"), ("gen 0 2 1", "gen 1 0 2"),
                     ("gen 0 2 1", "gen 0 1 2"), ("generators 1\ngen 0 2 1", "generators 0"),
                     ("split 2 visit 1 copy 2 1 0", "split 1 visit 1"),
                     ("copy 2 1 0", "copy 1 1 0"), ("visit 1", "visit 0"),
                     ("copy 2 1 0", "copy 2 2 0"), ("copy 2 1 0", "copy 2 1 1"),
                     ("visit 1 copy 2 1 0", "copy 2 1 0 visit 1"),
                     ("leaf", "cut"), ("nodes 2", "nodes 3\nleaf")):
        bad = raw.replace(old, new)
        assert bad != raw
        proof.write_text(bad)
        assert "invalid sparse coverage proof" in run([checker, graph, proof], False).stderr
    for old, new in (("nodes 2", "nodes 1"), ("leaf", "leaf trailing"),
                     ("sparse-cover-v1", "sparse-cover-v2")):
        proof.write_text(raw.replace(old, new))
        assert "cannot parse proof" in run([checker, graph, proof], False).stderr
    proof.write_text(raw.replace("order 2", "order 1").replace(
        "split 2 visit 1 copy 2 1 0", "split 1 visit 1"))
    run([checker, graph, proof], False)
    # This extra permutation really is an automorphism and sends 1 to 2,
    # but also moves the already fixed vertex 0.
    graph.write_text("p edge 4 0\n")
    raw = run([producer, graph, "4"]).stdout
    bad = raw.replace("generators 3", "generators 4").replace("nodes 4", "gen 3 2 1 0\nnodes 4")
    proof.write_text(bad)
    run([checker, graph, proof])
    bad = bad.replace("split 3 visit 1 copy 2 1 1", "split 3 visit 1 copy 2 1 3")
    assert bad != proof.read_text()
    proof.write_text(bad)
    run([checker, graph, proof], False)


def main():
    producer, checker = map(Path, sys.argv[1:])
    with tempfile.TemporaryDirectory() as output:
        graph, proof = Path(output) / "g.dimacs", Path(output) / "g.cover"
        cases = check_small(producer, checker, graph, proof)
        check_unsplit(producer, checker, graph, proof)
        hostile(producer, checker, graph, proof)
        check_tensors(producer, checker, Path(output))
        for n, edges, order, nodes in (
                (48, [], factorial(48), 48),
                (48, [(i, (i + 1) % 48) for i in range(48)], 96, 3),
                (24, [(2*i, 2*i+1) for i in range(12)], 2**12 * factorial(12), 12 + 12 + 1)):
            graph.write_text(dimacs([0] * n, edges))
            raw = run([producer, graph, "1000"]).stdout
            proof.write_text(raw)
            result = run([checker, graph, proof, str(nodes)]).stdout
            assert f"order {order}," in result
    print(f"sparse coverage verified on {cases} small trees and exhaustive map sets, "
          "five pairs that refinement does not split, three large orders, bound checks and hostile edits")


if __name__ == "__main__":
    main()
