"""Compare glued export and quartic ordinary-reduce against all 105 mate words.

Run with python3 tests/glued_reference.py --glued GLUED --quartic QUARTIC.
The executable arguments can be supplied independently. With neither, check
the pinned JSON and enumerate the reference cases.
"""

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from quartic_reference import (
    FLAGS, LOCAL, SLOTS, child, flag_move, gluing_input, literal_curvature,
    mask_word, moved, odd, ordinary_mask, quartic_moves, reference, topology_words,
)


def equal(actual, expected, field):
    if actual != expected:
        raise ValueError(f"{field}: got {actual!r}, expected {expected!r}")


class Tokens:
    def __init__(self, path):
        self.tokens = iter(path.read_text(encoding="ascii").split())

    def take(self):
        token = next(self.tokens, None)
        if token is None:
            raise ValueError("unexpected end of file")
        return token

    def tag(self, expected):
        equal(self.take(), expected, "tag")

    def integer(self, signed=False):
        token = self.take()
        if re.fullmatch(r"-?[0-9]+" if signed else r"[0-9]+", token) is None:
            raise ValueError(f"invalid integer {token!r}")
        return int(token)

    def integers(self, count):
        return tuple(self.integer() for _ in range(count))

    def end(self):
        equal(next(self.tokens, None), None, "trailing token")


def check_input(path, mates):
    free_left, _, _ = child(mates, 0)
    free_right, _, _ = child(mates, 1)
    expected = gluing_input(mates, free_left, free_right)
    source = Tokens(path)
    source.tag("quartic-gluing-v1")
    equal(source.integers(2), (1, 1), "child vertex counts")
    children = []
    for side in ("left", "right"):
        source.tag(side)
        local = source.integers(4)
        equal(local, tuple(4 if v is None else v for v in expected[side]), side)
        children.append(local)
    source.tag("joining")
    equal(source.integers(source.integer()), tuple(expected["joining"]), "joining")
    source.end()
    return tuple(children)


def child_group(local):
    free = tuple(i for i, mate in enumerate(local) if mate == 4)
    group = {p for p in LOCAL if all(local[p[i]] == (4 if mate == 4 else p[mate])
                                    for i, mate in enumerate(local))}
    image = {tuple(p[i] for i in free) for p in group}
    kernel = sum(tuple(p[i] for i in free) == free for p in group)
    return group, (len(group), len(image), kernel)


def check_generators(claim, field, identity, expected):
    claim.tag(field)
    generators = [claim.integers(len(identity)) for _ in range(claim.integer())]
    for move in generators:
        if move not in expected:
            raise ValueError(f"{field}: invalid generator {move!r}")
    found = {identity}
    todo = [identity]
    while todo:
        move = todo.pop()
        for generator in generators:
            image = tuple(generator[i] for i in move)
            if image not in found:
                found.add(image)
                todo.append(image)
    if found != expected:
        raise ValueError(f"{field}: generated {len(found)} of {len(expected)} expected moves")


def check_transport(mates, representative, transport, actions):
    if transport not in actions:
        raise ValueError(f"invalid flag transport {transport!r}")
    equal(moved(mates, transport), representative, "transport image")


def characters():
    result = {}
    for vertices, local, move in quartic_moves():
        left, right = map(odd, local)
        result[move] = (left != right, vertices == (1, 0), left)
    return result


def check_claim(path, mates, children, representative, actions, mask, coefficient):
    claim = Tokens(path)
    claim.tag("glued-v1")
    claim.tag("mates")
    equal(claim.integers(8), mates, "claimed input mates")
    claim.tag("representative")
    equal(claim.integers(8), representative, "canonical representative")
    claim.tag("transport")
    transport = claim.integers(8)
    check_transport(mates, representative, transport, actions)

    images = {move: moved(mates, move) for move in actions}
    full = {p for p, image in images.items() if image == mates}
    marked = {p for p in full if p[0] < 4}
    placements = {p[0] // 4 for p in full}
    (left, left_orders), (right, right_orders) = map(child_group, children)
    boundary_orbit = {moved(mates, flag_move((0, 1), local)) for local in product(left, right)}
    claim.tag("orders")
    equal(claim.integers(5), (len(full), len(set(images.values())), len(marked),
                             len(placements), len(boundary_orbit)), "orders")
    claim.tag("left")
    equal(claim.integers(3), left_orders, "left orders")
    claim.tag("right")
    equal(claim.integers(3), right_orders, "right orders")

    # Compare boundary effects in common coordinates, retaining both kernels.
    free = [i for i in SLOTS if mates[i] >= 4]
    image_left = {tuple(p[i] for i in free) for p in left}
    image_right = {tuple(mates[4 + p[mates[i] - 4]] for i in free) for p in right}
    equal(len(marked), left_orders[2] * right_orders[2] * len(image_left & image_right),
          "boundary intersection")

    # A marked transport must reach the same placement of the cut.
    marked_transport = min(p for p, image in images.items()
                           if p[0] // 4 == transport[0] // 4 and image == representative)

    def sign(group, move_to_rep, character):
        if any(actions[p][character] for p in group):
            return "0"
        return "-" if actions[move_to_rep][character] else "+"

    expected = (sign(full, transport, 0), sign(full, transport, 1),
                *(sign(marked, marked_transport, i) for i in range(3)))
    claim.tag("signs")
    equal(tuple(claim.take() for _ in expected), expected, "signs")

    check_generators(claim, "full-generators", FLAGS, full)
    check_generators(claim, "marked-generators", FLAGS, marked)
    check_generators(claim, "left-generators", SLOTS, left)
    check_generators(claim, "right-generators", SLOTS, right)
    claim.tag("basis")
    equal(claim.integer(), 1, "basis dimension")
    equal(claim.integer(), mask, "ordinary mask")
    numerator, denominator = claim.integer(signed=True), claim.integer()
    if denominator == 0:
        raise ValueError("zero basis denominator")
    equal(Fraction(numerator, denominator), coefficient, "written input's ordinary coordinate")
    claim.end()


def check_specialised(binary, mates, representative, actions, mask, coefficient):
    lines = subprocess.check_output(
        [binary, "ordinary-reduce", *map(str, mates)], encoding="ascii", timeout=10,
    ).splitlines()
    equal(len(lines), 3, "ordinary-reduce line count")
    equal(lines[0], f"mates {list(representative)}", "ordinary-reduce representative")
    match = re.fullmatch(r"transport \[([0-9]+(?:, [0-9]+){7})\]", lines[1])
    if match is None:
        raise ValueError(f"invalid ordinary-reduce transport {lines[1]!r}")
    transport = tuple(map(int, match[1].split(", ")))
    check_transport(mates, representative, transport, actions)
    basis = list(mask_word(representative, mask))
    expected = f"{coefficient.numerator}/{coefficient.denominator} * {basis}" if coefficient else "zero"
    equal(lines[2], expected, "ordinary-reduce result")


def reference_cases():
    for words in topology_words().values():
        representative = min(words)
        _, _, coordinates = literal_curvature(words)
        mask = ordinary_mask(representative, coordinates)
        unit = coordinates[mask_word(representative, mask)]
        for mates in sorted(words):
            yield mates, representative, mask, coordinates[mates] / unit


def compare(directory, glued, quartic):
    actions = characters()
    count = 0
    zero_count = 0
    for mates, representative, mask, coefficient in reference_cases():
        try:
            if glued is not None:
                source = directory / f"input-{count}.txt"
                claim = directory / f"claim-{count}.txt"
                subprocess.run([glued, "export", source, claim, "1", *map(str, mates)],
                               check=True, stdout=subprocess.PIPE, timeout=10)
                children = check_input(source, mates)
                check_claim(claim, mates, children, representative, actions, mask, coefficient)
            if quartic is not None:
                check_specialised(quartic, mates, representative, actions, mask, coefficient)
        except (OSError, ValueError, subprocess.SubprocessError) as error:
            raise SystemExit(f"mates {mates}: {error}") from error
        count += 1
        zero_count += coefficient == 0
    equal(count, 105, "reference count")
    return count, zero_count


def check_pinned():
    pinned = Path(__file__).with_name("data") / "quartic_reference.json"
    if (json.dumps(reference(), indent=2) + "\n").encode("ascii") != pinned.read_bytes():
        raise SystemExit(f"regenerated fixture differs from {pinned}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--glued", type=Path, help="built glued example")
    parser.add_argument("--quartic", type=Path, help="built specialised quartic example")
    args = parser.parse_args()
    check_pinned()
    with TemporaryDirectory(prefix="glued-reference-") as directory:
        count, zeros = compare(Path(directory),
                               args.glued and args.glued.resolve(),
                               args.quartic and args.quartic.resolve())
    checked = [name for name, binary in (("glued export", args.glued),
                                         ("quartic ordinary-reduce", args.quartic)) if binary]
    summary = f"{count} labelled mate words ({zeros} zero curvature contractions)"
    print(f"Pinned fixture agrees. Checked {', '.join(checked)} on {summary}." if checked
          else f"Pinned fixture agrees. Enumerated {summary}.")


if __name__ == "__main__":
    main()
