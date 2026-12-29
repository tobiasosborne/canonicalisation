"""Offline agreement of direct generation, subgraph power counting and Lean."""

from itertools import combinations
from random import Random
import subprocess
import sys


def run(cmd, data="", accept=True):
    p = subprocess.run(cmd, input=data, text=True, capture_output=True)
    assert (p.returncode == 0) == accept, (cmd, p.stdout[:200], p.stderr[:200])
    return p.stdout


def record(n, edges):
    return " ".join(map(str, [n] + [v for uv in edges for v in uv])) + "\n"


def strict(n, edges, deleted):
    # Independent definition using every nonempty proper edge subset.
    # Forest rank is the number of successful joins, even for parallel
    # copies, disconnected subgraphs and unused vertices.
    es = [e for e in edges if deleted not in e]
    assert len(es) == 2 * (n - 2)
    for k in range(1, len(es) + 1):
        for subset in combinations(es, k):
            color = list(range(n))
            rank = 0
            for u, v in subset:
                a, b = color[u], color[v]
                if a != b:
                    rank += 1
                    color = [a if c == b else c for c in color]
            if k == len(es):
                return k == 2 * rank
            if k >= 2 * rank:
                return False
    raise AssertionError("empty deletion")


def quartics(n):
    # Labelled loopless multigraphs by distributing residual degrees.
    degree = [4] * n
    edges = []

    def step(v, j):
        if v == n:
            yield list(edges)
        elif degree[v] == 0:
            yield from step(v + 1, v + 2)
        elif j < n:
            for w in range(j, n):
                if degree[w]:
                    degree[v] -= 1
                    degree[w] -= 1
                    edges.append((v, w))
                    yield from step(v, w)
                    edges.pop()
                    degree[v] += 1
                    degree[w] += 1

    yield from step(0, 1)


def subgraphs(rust, lean):
    rng = Random(48)
    graphs = []
    expected = []
    for n in range(3, 7):
        for e in quartics(n):
            if n == 6 and rng.randrange(17):
                continue
            rng.shuffle(e)
            e = [pair if rng.randrange(2) else pair[::-1] for pair in e]
            verdicts = {strict(n, e, v) for v in range(n)}
            assert len(verdicts) == 1
            graphs.append(record(n, e))
            expected.append(verdicts.pop())
    claims = run([rust, "check"], "".join(graphs))
    assert len(claims.splitlines()) == len(graphs)
    for g, want, line in zip(graphs, expected, claims.splitlines(), strict=True):
        kind, order, *payload = line.split()
        assert kind == ("P" if want else "C")
        assert " ".join([order, *payload[0 if want else 2:]]) + "\n" == g
    run([lean], claims)
    bad = next(c for c in claims.splitlines() if c.startswith("C "))
    _, n, m, w, *es = bad.split()
    raw = " ".join(es)
    for line in [
        "", "P 2 0 1 0 1 0 1 0 1", "P 3 1 2 0", "P 25", "P 3 " + "1 1 " * 6,
        f"P {n} {raw}", f"C {n} {m} {int(w)+1} {raw}", f"C {n} 0 0 {raw}",
        f"C {n} {int(m) + (1 << int(n))} {w} {raw}", "Q 2 0 0 0 1 0 0 0 1",
        "Q 2 0 0 0 0 1 2 0 1", "Q 2 0 0 0 0 1 1 0 2", "Q 2 0 1 1 0 1 1 0 1",
    ]:
        run([lean], line + "\n", False)
    for line in ["", "-3", "3 0 1", "25", "3 " + "0 0 " * 6, "3 " + "0 3 " * 6]:
        run([rust, "check"], line + "\n", False)
    print(f"{len(graphs)} labelled multigraphs checked by edge subsets at every deletion")


def main():
    rust, lean, *flags = sys.argv[1:]
    assert flags in ([], ["--deep"])
    subgraphs(rust, lean)
    maximum = "11" if flags else "7"
    graphs = run([rust, "list", maximum])
    labels = run([rust, "check"], graphs)
    assert all(c.startswith("P ") for c in labels.splitlines())
    assert len(labels.splitlines()) == (11376 if flags else 24)
    run([lean], labels)
    twists = run([rust, "twists"], graphs)
    run([lean], twists)
    sample = twists.splitlines()[0].split()
    assert sample[:2] == ["T", "9"]
    # Wrong terminal, empty side, non-permutation, or same graph at
    # both ends of a genuine non-isomorphic twist.
    for index, value in [(2, sample[3]), (6, "0"), (7, sample[8])]:
        bad = sample.copy()
        bad[index] = value
        run([lean], " ".join(bad) + "\n", False)
    bad = sample[:52] + sample[16:52]
    run([lean], " ".join(bad) + "\n", False)
    forest = run([rust, "forest"], graphs)
    run([lean], forest)
    fields = forest.split()
    # Corrupt the representative at a non-root, keeping the links fixed.
    assert fields[0] == "R"
    n, m, k = map(int, fields[1:4])
    # Reductions by the union of the extended moves. Products are
    # isolated here, before replacing them by their sorted factor words.
    savings = [0] * 12
    assert n == len(graphs.splitlines())
    for i, g in enumerate(graphs.splitlines()):
        loop = int(g.split()[0]) - 2
        savings[loop] += int(fields[4+3*i]) != i
    assert savings[7:int(maximum)+1] == [2, 10, 56, 363, 2490][:int(maximum)-6]
    # Forge a product equation, then a word of the same length.
    offset = 4 + 3*n + 2*m
    assert k > 0
    bad = fields.copy()
    bad[offset+1] = bad[offset]
    run([lean], " ".join(bad) + "\n", False)
    offset += 3*k
    while fields[offset+1] == "0":
        offset += 3 + int(fields[offset+2])
    bad = fields.copy()
    bad[offset+3] = str(n+1)
    run([lean], " ".join(bad) + "\n", False)
    i = next(i for i in range(n) if int(fields[5+3*i]))
    fields[4+3*i] = str(i)
    run([lean], " ".join(fields) + "\n", False)
    run([lean], "Q 2 0 0 0 0 1 1 1 0\n")
    print(f"{n} completions, {len(twists.splitlines())} twists, {k} product equations and the move forest replayed by Lean")


if __name__ == "__main__":
    main()
