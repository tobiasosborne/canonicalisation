"""Cross-check blocks-v1 with Lean insertion, Rust sorting and dense group closure."""

from argparse import ArgumentParser
from itertools import product
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import NamedTuple

from coset_replay import closure, image
from roundtrip import Action, Generator, Word, require, run


class Shape(NamedTuple):
    text: str
    width: int
    # Generators are signed lists of disjoint swaps of positions in the flat word.
    moves: tuple[tuple[bool, tuple[tuple[int, int], ...]], ...]


SLOT = Shape("slot", 1, ())


def row(*children: Shape) -> Shape:
    text = f"row {len(children)}"
    offset = 0
    moves = []
    for child in children:
        text += " " + child.text
        for sign, swaps in child.moves:
            moves.append((sign, tuple((i + offset, j + offset) for i, j in swaps)))
        offset += child.width
    return Shape(text, offset, tuple(moves))


def copies(sign: str, k: int, child: Shape) -> Shape:
    # Each child acts alone. Adjacent whole-copy exchanges generate the top group.
    expanded = row(*([child] * k))
    n = child.width
    moves = list(expanded.moves)
    for i in range(k - 1):
        moves.append((sign == "-", tuple((j, j + n) for j in range(i*n, (i+1)*n))))
    return Shape(f"copies {sign} {k} {child.text}", n * k, tuple(moves))


def expected(t: Shape, word: Word, alphabet: int) -> bytes:
    generators = []
    for sign, swaps in t.moves:
        positions = list(range(t.width))
        for i, j in swaps:
            positions[i], positions[j] = positions[j], positions[i]
        generators.append(Generator(sign, tuple(positions), tuple(range(alphabet))))
    action = Action(word, alphabet, tuple(generators))
    group = closure(action, action.generators)
    words = {g: image(g, word) for g in group}
    least = min(words.values())
    signs = {g.negative for g, w in words.items() if w == least}
    sign = "0" if len(signs) == 2 else "-" if True in signs else "+"
    stabiliser = sum(w == word for w in words.values())
    return (" ".join(map(str, (sign, len(group), stabiliser, *least))) + "\n").encode()


def compare(rust: Path, lean: Path, path: Path, text: str, answer: bytes | None) -> None:
    path.write_text(text, encoding="utf-8")
    for command in [(rust, path, "0"), (lean, path)]:
        result = run("blocks", *command)
        if answer is None:
            ok = result.returncode == 1 and not result.stdout and result.stderr
        else:
            ok = result.returncode == 0 and not result.stderr and result.stdout == answer
        require(bool(ok), f"{text!r}: wanted {answer!r}, got {result}")


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument("rust", type=Path)
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    pair = copies("-", 2, SLOT)
    shapes = [
        row(), SLOT, copies("-", 1, row()), copies("-", 0, pair),
        row(row(), pair, copies("-", 0, SLOT), SLOT, pair),
        copies("+", 2, pair), copies("-", 2, pair),
        copies("-", 2, row(SLOT, pair)),
        copies("+", 3, SLOT), copies("-", 3, SLOT),
    ]
    cases = [(shape, word) for shape in shapes for word in product(range(2), repeat=shape.width)]
    cases += [
        (copies("-", 5, SLOT), (2, 1, 4, 3, 0)),
        (copies("+", 3, pair), (4, 1, 0, 2, 1, 4)),
        (copies("-", 3, copies("+", 2, SLOT)), (0, 1, 2, 3, 1, 0)),
        (copies("-", 2, copies("-", 2, pair)), (4, 3, 1, 5, 2, 4, 5, 6)),
        (copies("+", 2, copies("-", 2, pair)), (4, 3, 1, 5, 3, 4, 1, 5)),
    ]
    malformed = [
        "", "blocks-v2 0 0 row 0", "blocks-v1 2 2 row 1 slot 1 0",
        "blocks-v1 1 1 slot 1", "blocks-v1 0 0 copies + 2 row 0",
        "blocks-v1 0 0 copies + 0 copies - 2 row 0",
        "blocks-v1 2 3 copies 0 2 slot 0 1", "blocks-v1 1 1 slot 0 1",
        "blocks-v1 2 2 row 2 slot", "blocks-v1 1 1 slot ０", "blocks-v1 1 2 slot 0_1",
        "blocks-v1 1 2 slot -1", "blocks-v1 0 0 row 999999999999",
        "blocks-v1 1 1 " + "row 1 " * 256 + "slot 0",
    ]
    with TemporaryDirectory() as folder:
        path = Path(folder) / "in.blocks"
        for shape, word in cases:
            m = max(word, default=-1) + 1
            text = f"blocks-v1 {len(word)} {m}\n{shape.text}\n" + " ".join(map(str, word))
            compare(args.rust, args.lean, path, text, expected(shape, word, m))

        # Non-enumerable cases. Reversal has odd parity at n = 66.
        for n in (66, 128):
            word = (0,) * n if n == 128 else tuple(reversed(range(n)))
            order = factorial(n)
            sign, mass = ("0", order) if n == 128 else ("-", 1)
            text = f"blocks-v1 {n} {n}\fcopies - {n} slot\r\n" + "\t".join(map(str, word))
            answer = " ".join(map(str, (sign, order, mass, *sorted(word)))) + "\n"
            compare(args.rust, args.lean, path, text, answer.encode())
        for text in malformed:
            compare(args.rust, args.lean, path, text, None)
        path.write_text("blocks-v1 1 1 cell 1 0 0", encoding="ascii")
        result = run("unsupported cell", args.lean, path)
        require(result.returncode == 1 and not result.stdout and b"cell" in result.stderr,
                "reference must refuse cells outside its proved fragment")

    print(f"Rust and Lean match {len(cases)} dense groups and two large exact formulas. "
          f"Both rejected {len(malformed)} malformed inputs. Lean refused the cell extension.")


if __name__ == "__main__":
    main()
