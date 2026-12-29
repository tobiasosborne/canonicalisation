"""Enumerate labelled wreath moves independently of the power formula."""

from argparse import ArgumentParser
from itertools import permutations, product
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory

from coset_replay import closure, image
from roundtrip import Action, Generator, ROOT, action_text, read_example, rejected, require, run


def enumerate_power(action: Action, n: int, negative: bool) -> tuple[str, str, str, str, str]:
    local = closure(action, action.generators)
    words = {g: image(g, action.word) for g in local}
    original = (action.word,) * n
    total, stabiliser = 0, 0
    best, signs = original, set()
    shared = {}
    for sigma in permutations(range(n)):
        odd = negative and sum(y < x for i, x in enumerate(sigma) for y in sigma[i+1:]) % 2
        for moves in product(local, repeat=n):
            word = tuple(words[moves[i]] for i in sigma)
            bit = bool(odd ^ (sum(g.negative for g in moves) % 2))
            view = (sigma, tuple((g.positions, g.labels) for g in moves), bit)
            shared[view] = word
            total += 1
            stabiliser += word == original
            if word < best:
                best, signs = word, set()
            if word == best:
                signs.add(bit)
    mass = sum(word == action.word for word in words.values())
    require(total == len(local)**n * factorial(n), "lost a move in the full group")
    require(stabiliser == mass**n * factorial(n), "wrong input stabiliser")
    require(best == (min(words.values()),) * n, "representative is not least")
    sign = "0" if len(signs) == 2 else "-" if True in signs else "+"
    bare = Generator(True, tuple(range(len(action.word))), tuple(range(action.alphabet)))
    divisor = 2 if bare in local else 1
    extra = divisor if n else 1
    visible, fixing = len(local) // divisor, mass // divisor
    require(len(shared) == visible**n * factorial(n) * extra, "wrong projected group")
    require(sum(w == original for w in shared.values()) == fixing**n * factorial(n) * extra,
            "wrong projected stabiliser")
    return (sign, f"{len(local)}^{n} * {n}!", f"{mass}^{n} * {n}!",
            f"{visible}^{n} * {n}! * {extra}", f"{fixing}^{n} * {n}! * {extra}")


def main() -> None:
    parser = ArgumentParser()
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    actions = [read_example(ROOT / f"examples/{case}.action") for case in ("negative", "contraction")]
    actions += [
        Action((0, 0), 1, (Generator(True, (1, 0), (0,)),)),
        Action((), 0, (Generator(True, (), ()),)),
        Action((), 0, ()),
    ]
    names = {"+": "Positive", "-": "Negative", "0": "Zero"}
    with TemporaryDirectory() as folder:
        src, out = Path(folder) / "base.action", Path(folder) / "base.coset"
        cases = 0
        for action in actions:
            src.write_text(action_text(action), encoding="ascii")
            canonical = list(min(image(g, action.word) for g in closure(action, action.generators)))
            reusable = None
            for n, sign in product(range(4), "+-"):
                bit, size, fix, projected, fixing = enumerate_power(action, n, sign == "-")
                suffix = f" {n} copies of {canonical} (group {size}, stabiliser {fix})\n"
                produced = run("produce", args.producer, src, str(n), sign)
                expected = (names[bit] + suffix).encode()
                require(produced.returncode == 0 and produced.stderr == expected,
                        f"expected {expected!r}, got {produced!r}")
                if reusable is None:
                    reusable = produced.stdout
                    out.write_bytes(reusable)
                require(produced.stdout == reusable, "the base proof should be reusable")
                checked = run("replay", args.checker, src, out, str(n), sign)
                expected = ("verified " + bit + suffix).encode()
                require(checked.returncode == 0 and checked.stdout == expected and not checked.stderr,
                        f"expected {expected!r}, got {checked!r}")
                checked = run("shared", args.checker, "--shared", src, out, str(n), sign)
                expected = (f"verified {bit} {n} copies of {canonical} "
                            f"(group {projected}, stabiliser {fixing})\n").encode()
                require(checked.returncode == 0 and checked.stdout == expected and not checked.stderr,
                        f"expected {expected!r}, got {checked!r}")
                cases += 1

        src.write_text(action_text(actions[1]), encoding="ascii")
        proof = run("million", args.producer, src, "250000", "+").stdout
        out.write_bytes(proof)
        checked = run("million", args.checker, src, out, "250000", "+")
        require(checked.returncode == 0 and not checked.stderr and checked.stdout == (
            b"verified + 250000 copies of [0, 1, 0, 1] "
            b"(group 8^250000 * 250000!, stabiliser 2^250000 * 250000!)\n"), str(checked))
        for n, exchange in (("-1", "+"), ("1_0", "-"), ("1", "0")):
            rejected("invalid power", run("power", args.checker, src, out, n, exchange),
                     b"canon-power-check: ")
        # Even with no copies, a forged base proof is invalid.
        out.write_bytes(proof.replace(b"result -", b"result +"))
        require(out.read_bytes() != proof, "mutation had no effect")
        for n in ("0", "250000"):
            rejected("wrong base sign", run("power", args.checker, src, out, n, "+"),
                     b"canon-power-check: ")
    print(f"Checked {cases} enumerated wreath products and their sign projections, a million repeated slots "
          f"({len(proof)} proof bytes) and five rejections.")


if __name__ == "__main__":
    main()
