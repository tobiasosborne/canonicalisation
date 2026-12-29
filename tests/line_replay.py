"""Replay actual word, curvature and algebra systems, then perturb the evidence."""

import argparse
from fractions import Fraction
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory


def run(cmd, ok=True):
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    assert p.returncode == (0 if ok else 1), (cmd, p.stdout, p.stderr)
    if not ok:
        assert not p.stdout
    return p.stdout


def reference(n, edges):
    """Eliminate rows with rational phase shifts, keeping the lowest free variable."""
    # Unlike a spanning tree, form a descending echelon system. A pivot
    # stores x_i = w x_j (j<i), or None to say that x_i is zero.
    pivots = {}

    def reduce(i):
        w = Fraction()
        while i in pivots:
            if pivots[i] is None:
                return None, None
            i, step = pivots[i]
            w += step
        return i, w % 1

    for a, b, step in edges:
        i, x = reduce(a)
        j, y = reduce(b)
        if i is None or j is None:
            if i != j:
                pivots[j if i is None else i] = None
        elif i == j:
            if (x + step - y) % 1:
                pivots[i] = None
        elif i < j:
            pivots[j] = (i, (x + step - y) % 1)
        else:
            pivots[i] = (j, (y - x - step) % 1)
    return [i for i in range(n) if i not in pivots], [reduce(i) for i in range(n)]


def replay(args, graph, cert, expected=None):
    words = graph.read_text().split()
    n, m = map(int, words[1:3])
    entries = iter(map(int, words[3:]))
    edges = [(i, j, Fraction(p, q)) for i, j, p, q in zip(*[entries] * 4)]
    assert len(edges) == m
    roots, values = reference(n, edges)
    if expected is not None:
        assert len(roots) == expected
    proof = run([args.producer, graph])
    if cert.exists():
        assert cert.read_text() == proof
    cert.write_text(proof)
    answer = run([args.checker, graph, cert]).splitlines()
    assert answer == [
        f"verified {n} variables {m} equations dimension {len(roots)}",
        " ".join(["roots", *map(str, roots)]),
    ], answer
    for (r, p), line in zip(values, proof.splitlines()[1:], strict=True):
        i, _, num, den, _ = line.split()
        assert (r is None) == (int(i) not in roots)
        if r is not None:
            assert r == int(i) and p == Fraction(int(num), int(den))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("producer", "checker", "example"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        out = Path(work)
        run([args.example, out])
        for name, dimension in [("alternating", 1), ("repeated", 0), ("curvature", 1),
                                ("untwisted", 4), ("projective", 1)]:
            replay(args, out / f"{name}.lines", out / f"{name}.forest", dimension)

        rng = Random(50112)
        # Repeated, isolated, empty, disconnected and contradictory equations.
        for case in range(24):
            n = case * 2
            potential = [Fraction(rng.randrange(60), 60) for _ in range(n)]
            data = [f"lines-v1 {n} {3*n}"]
            for _ in range(3*n):
                i, j = rng.randrange(n), rng.randrange(n)
                delta = potential[j] - potential[i]
                if case % 2 and rng.randrange(7) == 0:
                    delta += Fraction(1, 7)
                p = delta % 1
                data.append(f"{i} {j} {p.numerator} {p.denominator}")
            graph, cert = out / f"{case}.lines", out / f"{case}.forest"
            graph.write_text("\n".join(data))
            replay(args, graph, cert)

        graph, cert = out / "input", out / "claim"
        system = "lines-v1 4 4\n0 1 1 3\n1 2 1 6\n2 0 1 2\n3 3 1 2\n"
        # Deliberately use a different tree from the breadth-first producer.
        claim = "line-forest-v1 4\n0 0 0 1 -\n0 1 1 3 0\n0 2 1 2 1\n3 0 0 1 3\n"
        graph.write_text(system)
        cert.write_text(claim)
        assert run([args.producer, graph]) != claim
        assert run([args.checker, graph, cert]).endswith("roots 0\n")
        claims = [
            claim.replace("1 3 0", "2 6 0"),
            claim.replace("1 3 0", "2 3 0"),
            claim.replace("1 3 0", "1 0 0"),
            claim.replace("1 3 0", "1 3 -"),
            claim.replace("0 2 1 2 1", "0 1 1 2 1"),
            claim.replace("0 2 1 2 1", "0 2 1 2 0"),
            claim.replace("0 2 1 2 1", "1 2 1 2 1"),
            claim.replace("0 0 0 1 -", "0 0 0 1 3"),
            claim.replace("3 0 0 1 3", "3 0 0 1 -"),
            claim.replace("3 0 0 1 3", "3 0 0 1 4"),
            claim + "bad",
            claim[:-3],
        ]
        for bad in claims:
            cert.write_text(bad)
            run([args.checker, graph, cert], False)
        cert.write_text(claim)
        graph.write_text(system.replace("2 0 1 2", "2 0 1 3"))
        run([args.checker, graph, cert], False)
        invalid = [system + "bad", system.replace("1 6", "0 2"),
                   system.replace("1 6", "5 0"), system.replace("1 6", "1 18446744073709551616"),
                   system.replace("1 6", "4 3"), system.replace("2 0 1 2", "2 4 1 2"),
                   system.replace("0 1 1 3", "0 1 1_0 3"), system.replace("1 6", "1\u00a06")]
        for bad in invalid:
            graph.write_text(bad)
            run([args.producer, graph], False)
            run([args.checker, graph, cert], False)
        print(f"Checked 5 applications, 24 generated systems, an alternate proof and "
              f"{len(claims)+1+len(invalid)} rejections.")


if __name__ == "__main__":
    main()
