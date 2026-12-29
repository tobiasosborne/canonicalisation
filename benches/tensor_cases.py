"""Seeded tensor monomials as tensor-v1 files.

A case is a list of (tensor, count) groups and a word of labels. Names come
first, then pairs of labels for contractions. All indices have one type.
"""

from dataclasses import dataclass, replace
import random


@dataclass(frozen=True)
class Tensor:
    rank: int
    moves: tuple  # (negative, pullback) pairs that generate the slot group
    odd: bool = False


def full(rank: int, negative: bool) -> Tensor:
    moves = []
    for i in range(rank - 1):
        p = list(range(rank))
        p[i], p[i + 1] = i + 1, i
        moves.append((negative, tuple(p)))
    return Tensor(rank, tuple(moves))


VECTOR = Tensor(1, ())
PLAIN = Tensor(2, ())
RIEMANN = Tensor(4, ((True, (1, 0, 2, 3)), (True, (0, 1, 3, 2)), (False, (2, 3, 0, 1))))


@dataclass
class Case:
    name: str
    groups: list  # (Tensor, count)
    word: list
    names: int = 0
    metric: str = "+"

    def rows(self, word=None) -> list:
        word, start, rows = word or self.word, 0, []
        for kind, (tensor, count) in enumerate(self.groups):
            for _ in range(count):
                rows.append((kind, word[start:start + tensor.rank]))
                start += tensor.rank
        return rows

    def rewrite(self, rng: random.Random) -> tuple:
        """The same product with a random notation, and whether its sign changes."""
        negative, labels = False, list(range(self.names))
        pairs = [[p, p + 1] for p in range(self.names, len(self.word), 2)]
        rng.shuffle(pairs)
        for pair in pairs:
            if self.metric != "0" and rng.random() < 0.5:
                pair.reverse()
                negative ^= self.metric == "-"
            labels += pair
        word, start = [], 0
        for tensor, count in self.groups:
            order = rng.sample(range(count), count)
            if tensor.odd:
                negative ^= sum(a > b for i, a in enumerate(order) for b in order[i + 1:]) % 2 == 1
            for factor in order:
                first = start + factor * tensor.rank
                block = [labels[x] for x in self.word[first:first + tensor.rank]]
                for sign, p in rng.choices(tensor.moves, k=20 * tensor.rank) if tensor.moves else []:
                    block = [block[i] for i in p]
                    negative ^= sign
                word += block
            start += tensor.rank * count
        return replace(self, word=word), negative

    def document(self, word=None) -> str:
        """The tensor-v1 text."""
        lines = ["tensor-v1", "types 1", f"{self.metric} {(len(self.word) - self.names) // 2}"]
        lines.append(f"kinds {len(self.groups)}")
        for tensor, _ in self.groups:
            slots = " ".join(["0"] * tensor.rank)
            lines.append(f"commuting {'-' if tensor.odd else '+'} {tensor.rank} {slots} {len(tensor.moves)}")
            lines += [f"{'-' if s else '+'} {' '.join(map(str, p))}" for s, p in tensor.moves]
        lines.append(f"names {self.names}")
        lines += ["free 0"] * self.names
        rows = self.rows(word)
        lines.append(f"factors {len(rows)}")
        lines += [" ".join(map(str, [kind, *labels])) for kind, labels in rows]
        return "\n".join(lines) + "\n"


def wired(name: str, groups: list, wires: list, names: int = 0, **options) -> Case:
    """Join positions in pairs. A position alone gets the next name."""
    size = sum(tensor.rank * count for tensor, count in groups)
    word, name_count, pair_count = [None] * size, 0, 0
    for wire in wires:
        if len(wire) == 1:
            word[wire[0]] = name_count
            name_count += 1
        else:
            word[wire[0]] = names + 2 * pair_count
            word[wire[1]] = names + 2 * pair_count + 1
            pair_count += 1
    assert name_count == names and None not in word
    return Case(name, groups, word, names, **options)


def matching(name: str, groups: list, seed: int, names: int = 0, **options) -> Case:
    """A uniformly random contraction."""
    size = sum(tensor.rank * count for tensor, count in groups)
    ends = list(range(size))
    random.Random(seed).shuffle(ends)
    wires = [ends[i:i + 1] for i in range(names)]
    wires += [ends[i:i + 2] for i in range(names, size, 2)]
    return wired(name, groups, wires, names, **options)


def graph(name: str, tensor: Tensor, edges: list, **options) -> Case:
    """One tensor on each vertex of a regular graph."""
    used = {}
    wires = []
    for edge in edges:
        wire = []
        for vertex in edge:
            slot = used.get(vertex, 0)
            used[vertex] = slot + 1
            wire.append(vertex * tensor.rank + slot)
        wires.append(wire)
    assert set(used.values()) == {tensor.rank}
    return wired(name, [(tensor, len(used))], wires, **options)


def petersen() -> list:
    return ([(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
            + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])


def prism(n: int) -> list:
    return ([(i, (i + 1) % n) for i in range(n)] + [(n + i, n + (i + 1) % n) for i in range(n)]
            + [(i, n + i) for i in range(n)])


def hypercube(d: int) -> list:
    return [(v, v ^ 1 << b) for v in range(1 << d) for b in range(d) if not v >> b & 1]


def ring(name: str, tensor: Tensor, count: int, **options) -> Case:
    """A closed chain. Rank-four tensors have two lines to each neighbour."""
    half = tensor.rank // 2
    wires = [(i * tensor.rank + half + s, (i + 1) % count * tensor.rank + s)
             for i in range(count) for s in range(half)]
    return wired(name, [(tensor, count)], wires, **options)


def squares(name: str, tensor: Tensor, count: int, **options) -> Case:
    """Independent products T(a, b, ...) T(a, b, ...)."""
    r = tensor.rank
    return wired(name, [(tensor, 2 * count)],
                 [(2 * r * i + s, 2 * r * i + r + s) for i in range(count) for s in range(r)], **options)


def star(name: str, tensor: Tensor, leaf: Tensor = VECTOR, **options) -> Case:
    """One tensor with the same vector in every slot."""
    r = tensor.rank
    return wired(name, [(tensor, 1), (leaf, r)], [(s, r + s) for s in range(r)], **options)


def shared(name: str, first: Tensor, second: Tensor, **options) -> Case:
    """Two tensors with all their slots contracted in order."""
    r = first.rank
    return wired(name, [(first, 1), (second, 1)], [(s, r + s) for s in range(r)], **options)


def cases() -> list:
    """The products of the measurements."""
    a2, a3, s3 = full(2, True), full(3, True), full(3, False)
    a6, s6, s8 = full(6, True), full(6, False), full(8, False)
    spinor = Tensor(1, (), odd=True)
    result = [matching(f"riemann_{n}", [(RIEMANN, n)], 1) for n in (2, 4, 8, 16, 24, 48, 100)]
    result += [matching("riemann_free_8", [(RIEMANN, 8)], 1, names=4)]
    result += [squares(f"riemann_squares_{n}", RIEMANN, n) for n in (2, 4, 8)]
    result += [ring("riemann_ring_8", RIEMANN, 8)]
    result += [squares(f"field_squares_{n}", a2, n) for n in (4, 8, 16)]
    result += [ring(f"field_ring_{n}", a2, n) for n in (8, 9, 32, 33)]
    result += [squares(f"spinors_{n}", spinor, n, metric="-") for n in (4, 16)]
    result += [squares(f"spinors_zero_{n}", VECTOR, n, metric="-") for n in (4, 16)]
    result += [graph("petersen_f", a3, petersen()), graph("petersen_d", s3, petersen())]
    result += [graph("cube_f", a3, hypercube(3)), graph("prism_d_16", s3, prism(16))]
    result += [graph("hypercube_4", full(4, False), hypercube(4))]
    result += [star("vectors_6", s6), star("vectors_8", s8), star("vectors_zero_6", a6)]
    result += [shared("epsilon_6", a6, a6), shared("epsilon_zero_6", a6, s6)]
    result += [shared("epsilon_16", full(16, True), full(16, True))]
    result += [wired("chern_simons_11", [(full(11, True), 1), (full(4, True), 2), (a3, 1)],
                     [(s, 11 + s) for s in range(11)])]
    result += [matching(f"symmetric{r}_{n}", [(full(r, False), n)], 1) for r, n in ((4, 12), (6, 6), (8, 4), (8, 6))]
    return result
