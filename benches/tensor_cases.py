"""Seeded tensor monomials as tensor-v1 files and as SymPy arguments.

A case is a list of (tensor, count) groups and a word of labels. Names come
first, then pairs of labels for contractions. All indices have one type.
"""

from dataclasses import dataclass, field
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
    expect: str = ""  # "0" for a known zero
    scrambles: list = field(default_factory=list)

    def rows(self, word=None) -> list:
        word, start, rows = word or self.word, 0, []
        for kind, (tensor, count) in enumerate(self.groups):
            for _ in range(count):
                rows.append((kind, word[start:start + tensor.rank]))
                start += tensor.rank
        return rows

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
