"""Check the symmetry orders and class sizes of open networks and gluings in Lean.

The gluing example finds them by lifting from the boundary. Here every piece and
class is solved again as one word action, and Lean checks the certificate.
"""

from argparse import ArgumentParser
from math import comb, factorial
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from coset_replay import check_claim
from roundtrip import Action, action_text, read_example, rejected, require, run

# Legs on the two sides, pairs joined, and factors and ports hidden on the two
# sides, for the cases of examples/gluing.rs. All legs have the same type.
CASES = {"forms": (8, 8, 8, 4 + 8, 4 + 8), "scalars": (3, 4, 2, 4 + 3, 2 + 4)}
CLAIM = re.compile(
    rb"verified ([-+0]) (\[.*\]) \(group (\d+), stabiliser (\d+), (\d+) unsigned states\)\n")


def certify(case: str, producer: Path, checker: Path, action: Path, proof: Path) -> tuple:
    result = run(case, producer, action, "100000")
    require(result.returncode == 0 and not result.stderr, f"{case}: no certificate, got {result}")
    proof.write_bytes(result.stdout)
    result = run(case, checker, action, proof)
    claim = CLAIM.fullmatch(result.stdout)
    require(result.returncode == 0 and claim is not None,
            f"{case}: expected acceptance, got {result}")
    sign, word, *orders = claim.groups()
    return sign, word, *map(int, orders)


def check_layout(case: str, action: Action, sizes: tuple[int, ...]) -> None:
    """Match the word and generators with Lean's `gluingWord` and `gluing`."""
    left, right, pairs, hidden_left, hidden_right = sizes
    legs = left + right
    side = [s for i in range(max(left, right)) for s in (0, 1) if i < (left, right)[s]]
    labels = side + [None] + [0] * hidden_left + [1] * hidden_right
    require(len(action.word) == legs and action.alphabet == len(labels), f"{case}: wrong layout")
    joined = [i for i, mate in enumerate(action.word) if mate != legs]
    require(len(joined) == 2 * pairs and all(
        action.word[action.word[i]] == i and side[action.word[i]] != side[i] for i in joined),
        f"{case}: the word is not a matching of the two sides")
    for g in action.generators:
        moved = {labels[i] for i, image in enumerate(g.labels) if i != image}
        require(all(g.labels[g.positions[i]] == i for i in range(legs))
                and all(labels[i] == labels[image] for i, image in enumerate(g.labels))
                and g.labels[legs] == legs and len(moved) <= 1,
                f"{case}: a generator is not a symmetry of one side")


def mutations(checker: Path, folder: Path) -> int:
    """Certificates must not carry over to another gluing, sign or symmetry group."""
    def refuse(case: str, action: Action, proof: str) -> None:
        path = folder / "changed.action"
        path.write_text(action_text(action), encoding="ascii")
        rejected(case, run(case, checker, path, folder / proof), b"canon-check: ")

    first, second = (read_example(folder / f"scalars-{i}.action") for i in (0, 1))
    refuse("another gluing", second, "scalars-0.coset")
    # Exchanges of the three scalar factors leave the word alone.
    legs = range(len(first.word))
    hidden = [g for g in first.generators if g.positions == tuple(legs)]
    require(len(hidden) >= 2, "the kernel is missing from the exported action")
    refuse("no kernel", first._replace(
        generators=tuple(g for g in first.generators if g not in hidden)), "scalars-0.coset")
    refuse("odd kernel", first._replace(generators=tuple(
        g._replace(negative=True) if g in hidden else g for g in first.generators)),
        "scalars-0.coset")
    return 3


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    for name in ("example", "producer", "checker"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()

    with TemporaryDirectory() as temporary:
        folder = Path(temporary)
        result = run("example", args.example, folder)
        require(result.returncode == 0 and not result.stderr, f"example failed: {result}")
        rows = [line.split() for line in result.stdout.decode("ascii").splitlines()[1:]]
        totals = {row[0]: int(row[1]) for row in rows if len(row) == 2}
        rows = [row for row in rows if len(row) == 6]
        require(totals.keys() == CASES.keys(), f"unexpected cases {totals}")

        pieces: dict[str, int] = {}
        classes: dict[str, list[tuple[bytes, int]]] = {name: [] for name in CASES}
        checked = 0
        for name, order, kernel, image, sign, gluings in rows:
            require(int(order) == int(kernel) * int(image), f"{name}: inconsistent orders")
            # Sign 0 means that some counted symmetry is odd. Only a pinned piece
            # vanishes for that reason, since other symmetries can move the legs.
            claims = [(name, order, sign != "trivial")]
            if gluings == "-":
                claims.append((f"{name}-pinned", kernel, sign == "vanishing"))
            case = name.split("-")[0]
            certified = []
            for claim, expected, odd in claims:
                action = folder / f"{claim}.action"
                proof = action.with_suffix(".coset")
                found, word, group, stabiliser, states = certify(
                    claim, args.producer, args.checker, action, proof)
                require(stabiliser == int(expected),
                        f"{claim}: Lean counts {stabiliser} symmetries, expected {expected}")
                require((found == b"0") == odd, f"{claim}: Lean finds sign {found!r}")
                if case == "scalars":
                    check_claim(claim, read_example(action), proof.read_text(encoding="ascii"))
                certified.append((word, group, stabiliser, states))
                checked += 1
            word, group, stabiliser, states = certified[0]
            if gluings == "-":
                pieces[case] = pieces.get(case, 1) * stabiliser
            else:
                check_layout(name, read_example(folder / f"{name}.action"), CASES[case])
                require(states == int(gluings), f"{name}: Lean counts {states} gluings")
                require(group == pieces[case], f"{name}: the group of pairs has order {group}")
                classes[case].append((word, states))

        # Lean's `gluings_exhaust` shows that such a list leaves no class out.
        for case, (left, right, pairs, *_) in CASES.items():
            words = {word for word, _ in classes[case]}
            require(len(words) == len(classes[case]), f"{case}: a class appears twice")
            total = comb(left, pairs) * comb(right, pairs) * factorial(pairs)
            require(sum(size for _, size in classes[case]) == totals[case] == total,
                    f"{case}: the classes do not cover {total} gluings")
        refused = mutations(args.checker, folder)

    print(f"Lean confirmed the orders and signs of {checked} symmetry groups. The classes cover "
          + " and ".join(str(total) for total in totals.values())
          + f" gluings. {refused} changed actions were rejected.")


if __name__ == "__main__":
    main()
