#!/usr/bin/env python3
"""Build graph and signed tensor challenges in parallel representations.

The default set is generated offline. Use --public to read pinned DIMACS
inputs from the local cache, and --fetch to allow downloading the two
archives. See docs/frontier.md for the precise equivalence relation.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import random
from urllib.request import urlopen
from zipfile import ZipFile

from tensor_cases import Case, RIEMANN, Tensor, full, petersen

BASE = "https://pallini.di.uniroma1.it/library/undirected_dim/"
ARCHIVES = {
    "cfi": "d9216e526212334209b6fd26f03f6589cd53dfe5f754b5dfdab2492bf9377728",
    "pp": "75c71e3811e30bcc4a24a5e79fa7b927880bd0edf90b44d36059559330c9a3bf",
}
SAMPLES = {
    "cfi-194": "f7c303acf838d7d3a30282b749cf775117ae4f8474bfdb195257ae8f00c7ee88",
    "cfi-198": "03e5eb91d648956c07c2c50ebc025ee8dba80a4707d047a52eb3bf0723e37bc3",
    "cfi-200": "b90e5e502a86c8109d2a2d60cb6097af276ab7d22ad2635a1c0a79e8710c86d1",
    "pp-16-3": "ebce0e0ef3824235a3e3d8d3d83f8dd9ff0403aa43c997bd9aae0631aea35848",
    "pp-16-19": "9d465f170f6d56a9cb13335452e410ee4e4c44688e56ef713fcc1eeff1217a96",
    "pp-16-20": "d81f69a136bcb2320d76e29d37fb0d8758cfdd3f107aae3eb2e629ea81b5016f",
}


@dataclass(frozen=True)
class Graph:
    """A simple, connected regular graph with labelled colour classes."""

    name: str
    colours: tuple[int, ...]
    edges: tuple[tuple[int, int], ...]

    def adjacency(self):
        n = len(self.colours)
        adj = [set() for _ in range(n)]
        for u, v in self.edges:
            if not (0 <= u < n and 0 <= v < n and u != v and u not in adj[v]):
                raise ValueError(f"{self.name} has an invalid or repeated edge {(u, v)}")
            adj[u].add(v)
            adj[v].add(u)
        if not n or not adj[0] or len({len(a) for a in adj}) != 1:
            raise ValueError(f"{self.name} is empty or irregular")
        todo, reached = [0], {0}
        for u in todo:
            for v in adj[u] - reached:
                todo.append(v)
                reached.add(v)
        if len(reached) != n:
            raise ValueError(f"{self.name} is disconnected")
        return adj

    def check_plane(self, q):
        """Check incidence, including uniqueness of joins and meets."""
        adj, side = self.adjacency(), q * q + q + 1
        if Counter(self.colours) != {1: side, 2: side} or len(adj[0]) != q + 1:
            raise ValueError("wrong plane parameters")
        if any(self.colours[u] == self.colours[v] for u, v in self.edges):
            raise ValueError("edge within a colour")
        for u, v in combinations(range(len(adj)), 2):
            if self.colours[u] == self.colours[v] and len(adj[u] & adj[v]) != 1:
                raise ValueError("non-unique join or meet")

    def dimacs(self):
        lines = [f"p edge {len(self.colours)} {len(self.edges)}"]
        lines += [f"n {i} {c}" for i, c in enumerate(self.colours, 1) if c]
        lines += [f"e {u + 1} {v + 1}" for u, v in self.edges]
        return "\n".join(lines) + "\n"

    def tensor(self, symmetry: Tensor):
        """A vertex owns one slot per neighbour, in increasing neighbour order."""
        adj = self.adjacency()
        if len(adj[0]) != symmetry.rank:
            raise ValueError("wrong slot group for degree")
        order = sorted(range(len(adj)), key=self.colours.__getitem__)
        counts = Counter(self.colours)
        groups = [(symmetry, counts[c]) for c in sorted(counts)]
        ends = {}
        for i, (u, v) in enumerate(self.edges):
            ends[u, v], ends[v, u] = 2 * i, 2 * i + 1
        word = [ends[u, v] for u in order for v in sorted(adj[u])]
        case = Case(self.name, groups, word)
        # Reconstruct the coloured graph by forgetting slot order and gluing
        # consecutive dummy ends, independently of the incidence traversal.
        vertices = [None] * len(word)
        for u, (kind, row) in zip(order, case.rows(), strict=True):
            if sorted(counts)[kind] != self.colours[u]:
                raise ValueError("wrong tensor kind")
            for end in row:
                if vertices[end] is not None:
                    raise ValueError("endpoint reused")
                vertices[end] = u
        if tuple(zip(vertices[::2], vertices[1::2], strict=True)) != self.edges:
            raise ValueError("tensor incidence does not round trip")
        return case


def parse(name, text):
    header, *records = text.splitlines()
    tag, kind, n, m = header.split()
    if (tag, kind) != ("p", "edge") or not 1 <= int(n) <= 10_000:
        raise ValueError("expected DIMACS edge header")
    colours, edges = [0] * int(n), []
    for line in records:
        tag, x, y = line.split()
        i, j = int(x) - 1, int(y)
        if tag == "n" and 0 <= i < len(colours) and not colours[i] and j > 0:
            colours[i] = j
        elif tag == "e":
            edges.append((i, j - 1))
        else:
            raise ValueError(f"invalid DIMACS record {line!r}")
    if len(edges) != int(m):
        raise ValueError("incorrect edge count")
    g = Graph(name, tuple(colours), tuple(edges))
    g.adjacency()
    return g


def public(cache, fetch):
    for family, digest in ARCHIVES.items():
        path = cache / f"{family}.zip"
        if not path.exists():
            if not fetch:
                raise FileNotFoundError(f"{path} missing. Pass --fetch to download both archives")
            with urlopen(BASE + path.name, timeout=60) as response:
                data = response.read(12_000_000)
            if sha256(data).hexdigest() != digest:
                raise ValueError(f"unexpected download for {path.name}")
            path.write_bytes(data)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected archive {path}")
        with ZipFile(path) as archive:
            for name, checksum in SAMPLES.items():
                if not name.startswith(family + "-"):
                    continue
                with archive.open(f"{family}/{name}") as source:
                    data = source.read(64_000)
                if sha256(data).hexdigest() != checksum:
                    raise ValueError(f"changed graph {name}")
                g = parse(name, data.decode("ascii"))
                if family == "pp":
                    g.check_plane(16)
                elif set(g.colours) != {0} or len(g.colours) != 10 * int(name[4:]) or len(g.adjacency()[0]) != 3:
                    raise ValueError("wrong CFI benchmark")
                yield g


def plane(q):
    """Points and lines represented by normalised homogeneous coordinates."""
    if q < 2 or any(q % i == 0 for i in range(2, q)):
        raise ValueError("only prime fields in the synthetic family")
    pts = [(1, i, j) for i, j in product(range(q), repeat=2)]
    pts += [(0, 1, j) for j in range(q)] + [(0, 0, 1)]
    n = len(pts)
    graph = Graph(f"pg-{q}", (1,) * n + (2,) * n, tuple(
        (i, n + j) for i, p in enumerate(pts) for j, line in enumerate(pts)
        if sum(a * b for a, b in zip(p, line)) % q == 0))
    graph.check_plane(q)
    return graph


def synthetic():
    yield Graph("tetrahedron", (0,) * 4, tuple(combinations(range(4), 2)))
    yield Graph("bipartite", (0,) * 6, tuple(product(range(3), range(3, 6))))
    yield Graph("petersen", (0,) * 10, tuple(petersen()))
    yield plane(2)
    yield plane(3)
    yield Graph("curvature-13", (0,) * 13, tuple(
        (i, (i + step) % 13) for i in range(13) for step in (1, 3)))


def emit(output, graph, seed):
    rank = len(graph.adjacency()[0])
    (output / (graph.name + ".dimacs")).write_text(graph.dimacs(), encoding="ascii")
    modes = {"symmetric": full(rank, False), "alternating": full(rank, True)}
    if graph.name == "curvature-13":
        modes["riemann"] = RIEMANN
    for mode, symmetry in modes.items():
        case = graph.tensor(symmetry)
        prefix = f"{graph.name}-{mode}"
        # Independent renaming of pairs, flips, slot moves and factor shuffles.
        changed, negative = case.rewrite(random.Random(seed))
        # A fixed even number of adjacent swaps would otherwise miss the
        # sign comparison in every alternating case.
        if mode == "alternating" and not negative:
            changed.word[0], changed.word[1] = changed.word[1], changed.word[0]
            negative = True
        for suffix, sample in [("", case), ("-moved", changed)]:
            if sorted(sample.word) != list(range(2 * len(graph.edges))):
                raise ValueError("missing or repeated end after rewrite")
            (output / (prefix + suffix + ".tensor")).write_text(sample.document(), encoding="ascii")
        print(prefix, len(graph.colours), rank, len(case.word), "-" if negative else "+", sep=",")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("target/frontier"))
    parser.add_argument("--public", action="store_true", help="include pinned DIMACS instances")
    parser.add_argument("--fetch", action="store_true", help="download missing archives, implies --public")
    parser.add_argument("--seed", type=int, default=617)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    print("case,vertices,rank,slots,rewrite_sign")
    for g in synthetic():
        emit(args.out, g, args.seed)
    if args.public or args.fetch:
        for g in public(args.out, args.fetch):
            emit(args.out, g, args.seed)


if __name__ == "__main__":
    main()
