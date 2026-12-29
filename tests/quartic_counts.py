"""Check quartic counts against the definition of the group action.

Run with python3 tests/quartic_counts.py PRODUCER [--vertices N], where
PRODUCER is the built quartic_counts example.

For each orbit of matchings, list the whole stabiliser and average the
character of the slot representation over it. The averages add up to the
dimension of the space of contractions. Nothing here uses cycle indices,
generating functions or modular arithmetic.
"""

import argparse
from collections import Counter
from collections.abc import Iterator
from itertools import permutations
import subprocess
import sys

Slots = tuple[int, ...]

PERMUTATIONS = tuple(permutations(range(4)))
# Rows are the irreducible representations 4, 31, 22, 211 and 1111.
CHARACTERS = {
    (1, 1, 1, 1): (1, 3, 2, 3, 1),
    (1, 1, 2): (1, 1, 0, -1, -1),
    (2, 2): (1, -1, 2, -1, 1),
    (1, 3): (1, 0, -1, 0, 1),
    (4,): (1, -1, 0, 1, -1),
}


def cycle_type(permutation: Slots) -> Slots:
    lengths = []
    unseen = set(range(len(permutation)))
    while unseen:
        start = current = min(unseen)
        length = 0
        while current in unseen:
            unseen.remove(current)
            current = permutation[current]
            length += 1
        assert current == start
        lengths.append(length)
    return tuple(sorted(lengths))


def matchings(free: Slots) -> Iterator[dict[int, int]]:
    if not free:
        yield {}
        return
    first = free[0]
    for index in range(1, len(free)):
        for rest in matchings(free[1:index] + free[index + 1 :]):
            yield {first: free[index], free[index]: first, **rest}


def image(matching: Slots, generator: Slots) -> Slots:
    result = [0] * len(matching)
    for slot, mate in enumerate(matching):
        result[generator[slot]] = generator[mate]
    return tuple(result)


def representatives(n: int) -> list[Slots]:
    """Return one matching from each orbit by flooding along generators."""
    identity = list(range(4 * n))
    generators = []
    for v in range(n):
        for slot in range(3):
            swap = identity.copy()
            swap[4 * v + slot], swap[4 * v + slot + 1] = 4 * v + slot + 1, 4 * v + slot
            generators.append(tuple(swap))
    for v in range(n - 1):
        swap = identity.copy()
        swap[4 * v : 4 * v + 8] = identity[4 * v + 4 : 4 * v + 8] + identity[4 * v : 4 * v + 4]
        generators.append(tuple(swap))

    seen = set()
    found = []
    for table in matchings(tuple(identity)):
        root = tuple(table[slot] for slot in identity)
        if root in seen:
            continue
        seen.add(root)
        found.append(root)
        stack = [root]
        while stack:
            current = stack.pop()
            for generator in generators:
                following = image(current, generator)
                if following not in seen:
                    seen.add(following)
                    stack.append(following)
    return found


def stabiliser(matching: Slots) -> Iterator[tuple[Slots, tuple[Slots, ...]]]:
    """List pairs of a vertex permutation and the slot permutation of each vertex."""
    n = len(matching) // 4

    def extend(targets: Slots, local: tuple[Slots, ...]) -> Iterator:
        v = len(targets)
        if v == n:
            yield targets, local
            return
        for target in set(range(n)) - set(targets):
            for permutation in PERMUTATIONS:
                chosen = targets + (target,)
                slots = local + (permutation,)

                def move(slot: int) -> int:
                    return 4 * chosen[slot // 4] + slots[slot // 4][slot % 4]

                if all(
                    matching[move(slot)] == move(matching[slot])
                    for slot in range(4 * v, 4 * v + 4)
                    if matching[slot] < 4 * v + 4
                ):
                    yield from extend(chosen, slots)

    yield from extend((), ())


def wreath_characters(targets: Slots, local: tuple[Slots, ...]) -> tuple[int, ...]:
    """Evaluate each irreducible representation's tensor power with exchanges."""
    result = (1,) * 5
    unseen = set(range(len(targets)))
    while unseen:
        v = min(unseen)
        holonomy = tuple(range(4))
        while v in unseen:
            unseen.remove(v)
            holonomy = tuple(local[v][slot] for slot in holonomy)
            v = targets[v]
        values = CHARACTERS[cycle_type(holonomy)]
        result = tuple(x * y for x, y in zip(result, values))
    return result


def connected(matching: Slots) -> bool:
    reached = set()
    stack = [0]
    while stack:
        v = stack.pop()
        if v not in reached:
            reached.add(v)
            stack.extend(matching[slot] // 4 for slot in range(4 * v, 4 * v + 4))
    return 4 * len(reached) == len(matching)


def expected(n: int) -> dict[tuple[int, bool], list[int]]:
    """Return [all, connected] by representation and whether loops are allowed."""
    totals: dict[tuple[int, bool], list[int]] = {
        (row, loops): [0, 0] for row in range(5) for loops in (False, True)
    }
    for matching in representatives(n):
        characters = Counter()
        order = 0
        for element in stabiliser(matching):
            order += 1
            for row, value in enumerate(wreath_characters(*element)):
                characters[row] += value
        loop = any(slot // 4 == mate // 4 for slot, mate in enumerate(matching))
        for row in range(5):
            dimension, remainder = divmod(characters[row], order)
            assert remainder == 0 and dimension >= 0
            for loops in (False, True):
                if loops or not loop:
                    totals[row, loops][0] += dimension
                    totals[row, loops][1] += dimension * connected(matching)
    return totals


def produced(producer: str, row: int, loops: bool, n: int) -> list[list[int]]:
    kind = ",".join(str(int(index == row)) for index in range(5))
    if not loops:
        kind += ":loopless"
    output = subprocess.run(
        [producer, kind, str(n)], check=True, capture_output=True, text=True
    ).stdout.split()
    assert output[0] == "vertices,all,connected"
    table = [[int(field) for field in line.split(",")] for line in output[1:]]
    assert [line[0] for line in table] == list(range(n + 1))
    assert table[0] == [0, 1, 0]
    return [line[1:] for line in table]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("producer")
    parser.add_argument("--vertices", type=int, default=3, choices=range(1, 5))
    arguments = parser.parse_args()

    tables = {
        (row, loops): produced(arguments.producer, row, loops, arguments.vertices)
        for row in range(5)
        for loops in (False, True)
    }
    checks = 0
    for n in range(1, arguments.vertices + 1):
        for (row, loops), answer in expected(n).items():
            if tables[row, loops][n] != answer:
                name = ("4", "31", "22", "211", "1111")[row]
                print(
                    f"representation {name}, loops {loops}, {n} vertices: "
                    f"expected {answer}, got {tables[row, loops][n]}",
                    file=sys.stderr,
                )
                return 1
            checks += 2
    print(f"{checks} quartic counts agree with the group action")
    return 0


if __name__ == "__main__":
    sys.exit(main())
