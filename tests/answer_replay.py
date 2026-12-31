"""Check compact proposals, trust boundaries and exact unsigned replay budgets."""

from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory

from coset_replay import closure, image, then
from roundtrip import Action, Generator, action_text, require, run, small_actions


def inspect(case, action, proposal):
    """Enumerate the signed group. Compare all maps, not just image and order."""
    group = closure(action, action.generators)
    words = {g: image(g, action.word) for g in group}
    least = min(words.values())
    fixers = {g for g in group if words[g] == action.word}
    moves = {g for g in group if words[g] == least}
    bits = {g.negative for g in moves}
    sign = "0" if len(bits) == 2 else "-" if True in bits else "+"
    tokens = iter(proposal.decode("ascii").split())

    def expect(token):
        got = next(tokens, None)
        require(got == token, f"{case}: expected {token!r}, got {got!r}")

    def element():
        bit = next(tokens)
        require(bit in ("+", "-"), f"{case}: malformed generator sign")
        positions = tuple(int(next(tokens)) for _ in action.word)
        labels = tuple(int(next(tokens)) for _ in range(action.alphabet))
        return Generator(bit == "-", positions, labels)

    expect("answer-v1")
    expect("result")
    expect(sign)
    for value in least:
        expect(str(value))
    expect("transporter")
    t = element()
    expect("fixers")
    supplied = tuple(element() for _ in range(int(next(tokens))))
    expect("order")
    expect(str(len(fixers)))
    expect(None)
    require(t in moves, f"{case}: inadmissible transport")
    require(closure(action, supplied) == fixers, f"{case}: wrong subgroup")
    require({then(k, t) for k in fixers} == moves, f"{case}: incorrect transport fibre")
    return f"verified {sign} {list(least)} (stabiliser {len(fixers)})\n".encode()


def replay(producer, checker, inp, out):
    involution = Action((1, 0), 2, (Generator(True, (1, 0), (0, 1)),))
    coupled = Action((1, 0), 5, (Generator(True, (1, 0), (0, 1, 3, 4, 2)),))
    cases = [("negative swap", involution), ("hidden three-cycle", coupled), *small_actions()]
    for case, action in cases:
        inp.write_text(action_text(action), encoding="ascii")
        images = len({image(g, action.word) for g in closure(action, action.generators)})
        result = run(case, producer, inp, "20000", str(images))
        require(result.returncode == 0 and not result.stderr, f"{case}: {result}")
        expected = inspect(case, action, result.stdout)
        out.write_bytes(result.stdout)
        checked = run(case, checker, inp, out, str(images))
        require(checked.returncode == 0 and not checked.stderr and checked.stdout == expected,
                f"{case}: expected {expected!r}, got {checked}")
        for short in (run(case, producer, inp, "20000", str(images - 1)),
                      run(case, checker, inp, out, str(images - 1))):
            require(short.returncode != 0 and not short.stdout and b"inconclusive" in short.stderr,
                    f"{case}: failed to report exhaustion, got {short}")
    return len(cases)


def adversarial(producer, checker, inp, out):
    action = "action-v1 2 2 2  1 0  - 1 0 0 1  - 0 1 0 1"
    full = "answer-v1 result 0 0 1 transporter - 1 0 0 1 fixers 1 - 0 1 0 1 order 2"
    partial = "answer-v1 result - 0 1 transporter - 1 0 0 1 fixers 0 order 1"
    nonminimum = full.replace("result 0 0 1 transporter - 1 0", "result 0 1 0 transporter + 0 1")
    wrong_group = "action-v1 2 2 1  1 0  - 1 0 0 1"
    wrong_character = wrong_group.replace(" - ", " + ")
    mutations = [
        (full, "witnesses", 0, "reachable [0, 1] (stabiliser at least 2, zero witnessed)"),
        (full, "2", 0, "verified 0 [0, 1] (stabiliser 2)"),
        (full, "1", 2, "inconclusive"),
        (partial, "witnesses", 0, "reachable [0, 1] (stabiliser at least 1)"),
        (partial, "2", 1, "rejected"),
        (nonminimum, "witnesses", 0, "reachable [1, 0] (stabiliser at least 2, zero witnessed)"),
        (nonminimum, "2", 1, "rejected"),
        # Both routes to the minimum are legitimate. Duplicate fixers do
        # not change the subgroup or its order.
        (full.replace("transporter -", "transporter +"), "2", 0, "verified 0"),
        (full.replace("fixers 1", "fixers 2 - 0 1 0 1"), "2", 0, "verified 0"),
        # A dropped generator cannot keep the full order, even at witness scope.
        (partial.replace("order 1", "order 2"), "witnesses", 1, "rejected"),
        # Numeric tokens follow action-v1. Leading zeros are legal, signs and
        # separators inside a number are not. An order row cannot be repeated.
        (full.replace("order 2", "order 002"), "002", 0, "verified 0"),
        (full.replace("order 2", "order 0_2"), "2", 1, "invalid"),
        (full.replace("order 2", "order +2"), "2", 1, "invalid"),
        (full + " order 2", "2", 1, "invalid"),
        (full, "0_2", 1, "invalid"),
        (full, "+2", 1, "invalid"),
        (full.replace("order 2", "order 3"), "0", 1, "rejected"),
        (full.replace("result 0", "result +"), "witnesses", 1, "rejected"),
        (full.replace("transporter - 1 0", "transporter - 0 1"), "witnesses", 1, "rejected"),
        (full.replace("fixers 1 - 0 1", "fixers 1 - 1 0"), "witnesses", 1, "rejected"),
        (full.replace("transporter - 1 0", "transporter - 1 1"), "2", 1, "invalid"),
        (full.replace("result 0 0 1", "result 0 0 2"), "2", 1, "invalid"),
        (full + " complete", "2", 1, "invalid"),
        (full.replace("answer-v1", "answer-v2"), "2", 1, "invalid"),
        (full, "2x", 1, "invalid"),
    ]
    # Even a complete claim can fit two actions. The word is already least
    # and has a trivial stabiliser in both, but their orbit sizes differ.
    least = "answer-v1 result + 0 1 transporter + 0 1 0 1 fixers 0 order 1"
    swap = "action-v1 2 2 1  0 1  - 1 0 0 1"
    tests = [(action, *case) for case in mutations] + [
        ("action-v1 2 2 0  0 1", least, "1", 0, "verified +"),
        (swap, least, "1", 2, "inconclusive"),
        (swap, least, "2", 0, "verified +"),
        (wrong_group, full, "witnesses", 1, "rejected"),
        (wrong_character, partial, "witnesses", 1, "rejected"),
        (action.replace("  1 0  ", "  0 1  "), full, "witnesses", 1, "rejected"),
        (action.replace("  1 0  ", "  9 1  "), full, "0", 1, "rejected"),
    ]
    for source, claim, level, code, message in tests:
        inp.write_text(source, encoding="ascii")
        out.write_text(claim, encoding="ascii")
        checked = run(claim, checker, inp, out, level)
        expected = checked.stderr if code else checked.stdout
        require(checked.returncode == code and expected.startswith(message.encode())
                and not (checked.stdout if code else checked.stderr), f"{claim}: {checked}")

    inp.write_text(action, encoding="ascii")
    attempts = [run(action, producer, inp, "16", *args) for args in ([], ["witnesses"], ["2"])]
    require(all(r.returncode == 0 and r.stdout == attempts[0].stdout for r in attempts),
            "replay requests changed the serialised claim")
    exhausted = run(action, producer, inp, "0")
    require(exhausted.returncode != 0 and not exhausted.stdout and b"inconclusive" in exhausted.stderr,
            f"zero production budget leaked a claim: {exhausted}")
    return len(tests)


def main():
    parser = ArgumentParser()
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as folder:
        inp = Path(folder) / "problem.action"
        out = Path(folder) / "proposal.answer"
        accepted = replay(args.producer, args.checker, inp, out)
        checks = adversarial(args.producer, args.checker, inp, out)
        print(f"answer replay: {accepted} independent groups at and below capacity, "
              f"{checks} claim and scope checks")


if __name__ == "__main__":
    main()
