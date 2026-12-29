"""Check Rust coset-v1 claims in Lean and compare full finite subgroups independently."""

from argparse import ArgumentParser
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory

from roundtrip import (
    ROOT, Action, Generator, Word, action_text, read_example, rejected, require, run, small_actions,
)


def then(g: Generator, h: Generator) -> Generator:
    return Generator(
        g.negative ^ h.negative,
        tuple(g.positions[i] for i in h.positions),
        tuple(h.labels[i] for i in g.labels),
    )


def image(g: Generator, x: Word) -> Word:
    return tuple(g.labels[x[i]] for i in g.positions)


def closure(a: Action, generators: tuple[Generator, ...]) -> set[Generator]:
    identity = Generator(False, tuple(range(len(a.word))), tuple(range(a.alphabet)))
    seen = {identity}
    todo = [identity]
    while todo:
        g = todo.pop()
        for h in generators:
            u = then(g, h)
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return seen


def check_claim(case: str, a: Action, proof: str) -> bytes:
    """Compare actual elements and both transporter cosets, including invisible kernels."""
    group = closure(a, a.generators)
    words = {g: image(g, a.word) for g in group}
    least = min(words.values())
    fixers = {g for g in group if words[g] == a.word}
    moves = {g for g in group if words[g] == least}
    targets = {g for g in group if image(g, least) == least}
    bits = {g.negative for g in moves}
    sign = "0" if len(bits) == 2 else "-" if True in bits else "+"
    tokens = proof.split()
    require(tokens[0] == "coset-v1", f"{case}: wrong proof header")
    i = tokens.index("result")
    require(tokens[i+1] == sign and tuple(map(int, tokens[i+2:i+2+len(least)])) == least,
            f"{case}: expected {sign} {least}")

    def element(j: int) -> Generator:
        n = len(a.word)
        require(tokens[j] in ("+", "-"), f"{case}: invalid sign")
        return Generator(tokens[j] == "-", tuple(map(int, tokens[j+1:j+1+n])),
                         tuple(map(int, tokens[j+1+n:j+1+n+a.alphabet])))

    t = element(tokens.index("transporter") + 1)
    j = tokens.index("fixers")
    supplied = tuple(element(j+2+k*(1+len(a.word)+a.alphabet)) for k in range(int(tokens[j+1])))
    require(t in moves, f"{case}: foreign or incorrect transporter")
    require(set(supplied) <= fixers and closure(a, supplied) == fixers,
            f"{case}: wrong stabiliser subgroup")
    require({then(k, t) for k in fixers} == moves == {then(t, k) for k in targets},
            f"{case}: wrong transporter fibre")
    require(any(k.negative for k in supplied) == (sign == "0"), f"{case}: wrong sign kernel")
    return (f"verified {sign} {list(least)} (group {len(group)}, stabiliser {len(fixers)}, "
            f"{len(set(words.values()))} unsigned states)\n").encode()


def accepted(case: str, checker: Path, a: Action, proof: str, inp: Path, out: Path) -> None:
    expected = check_claim(case, a, proof)
    inp.write_text(action_text(a), encoding="ascii")
    out.write_text(proof, encoding="ascii")
    result = run(case, checker, inp, out)
    require(result.returncode == 0 and result.stdout == expected and not result.stderr,
            f"{case}: expected {expected!r}, got {result}\n{proof}")


def hand_cases(checker: Path, inp: Path, out: Path) -> tuple[int, int]:
    negative = read_example(ROOT / "examples/negative.action")
    example = (ROOT / "examples/negative.coset").read_text(encoding="ascii")
    trivial = "program 0 strong 0 levels 0"
    swap = "program 0 strong 1 1 levels 1\n0 1 1 0 0"
    implicit = example.replace("search 3\nsplit 2 0 1 0\nprune", "search 2\nsplit 1 1 0")
    equal = Action((0, 0), 1, (Generator(True, (1, 0), (0,)),))
    zero = (f"coset-v1 group {swap}\nfixers 1 - 1 0 0\nstabiliser {swap}\n"
            "result 0 0 0\ntransporter + 0 1 0\nsearch 2\nsplit 1 0 1 0 0\nleaf\n")
    reuse = zero.replace("search 2\nsplit 1 0 1 0 0\nleaf", "search 3\nsplit 2 0 1 0\nleaf\nreuse 1")
    collapsed = zero.split("search")[0] + "search 1 leaf"
    # The parity point is the only point moved. Omitting its level is unsound.
    odd = Action((), 0, (Generator(True, (), ()),))
    hidden = (f"coset-v1 group {swap}\nfixers 1 -\nstabiliser {swap}\n"
              "result 0\ntransporter +\nsearch 1 leaf")
    # Each of the two depth-one subtrees uses the second transposition.
    # The extra supplied generator maps the same two siblings but moves base 0.
    pair = Action((0, 0, 0, 0), 1, (
        Generator(False, (1, 0, 2, 3), (0,)), Generator(False, (0, 1, 3, 2), (0,)),
    ))
    two = "program 0 strong 2 2 1 levels 2\n0 2 1 0 1\n2 1 1 0 0"
    double = (f"coset-v1 group {two}\nfixers 3\n+ 1 0 2 3 0\n+ 0 1 3 2 0\n+ 1 0 3 2 0\n"
              f"stabiliser {two}\nresult + 0 0 0 0\ntransporter + 0 1 2 3 0\n"
              "search 3\nsplit 1 0 1 0 0\nsplit 1 0 1 0 1\nleaf")
    # Squaring an unmaterialised composition would expand into 2^80 calls.
    ops = "".join(f"* {j} {j} " for j in range(1, 81))
    program = example.replace("program 0 strong 1 1",
                              f"program 81 {ops}/ 1 81 strong 1 82")
    positives = [
        ("explicit", negative, example), ("implicit", negative, implicit),
        ("whitespace", negative, "\t\r\n" + implicit.replace(" ", "\f")),
        ("straight-line program", negative, program),
        ("negative transfer", equal, zero), ("negative reuse", equal, reuse),
        ("tied collapse", equal, collapsed), ("invisible sign", odd, hidden),
        ("two-level transfer", pair, double),
    ]
    for case, a, proof in positives:
        accepted(case, checker, a, proof, inp, out)

    bad = [
        ("trailing token", negative, example + "extra"),
        ("version", negative, example.replace("v1", "v2")),
        ("non-ASCII count", negative, example.replace("search 3", "search ３")),
        ("invalid decimal", negative, example.replace("search 3", "search 0_3")),
        ("huge count", negative, example.replace("search 3", f"search {10**40}")),
        ("truncated program", negative, example.replace("program 0", "program 1 *", 1)),
        ("unknown operation", negative, program.replace("*", "?", 1)),
        ("circular program", negative, program.replace("* 1 1", "* 2 1", 1)),
        ("bad operand", negative, program.replace("/ 1 81", "/ 1 99")),
        ("wrong product", negative, program.replace("/ 1 81", "/ 1 1")),
        ("invalid strong id", negative, example.replace("strong 1 1", "strong 1 2")),
        ("omitted group", negative, example.replace(swap, trivial)),
        ("prefix overflow", negative, example.replace("0 1 1 0 0", "0 2 1 0 0")),
        ("base overflow", negative, example.replace("0 1 1 0 0", "6 1 1 0 0")),
        ("duplicate image", negative, example.replace("0 1 1 0 0", "2 1 1 0 0")),
        ("forward edge", negative, example.replace("0 1 1 0 0", "0 1 1 1 0")),
        ("unknown generator", negative, example.replace("0 1 1 0 0", "0 1 1 0 1")),
        ("missing orbit", negative, example.replace("0 1 1 0 0", "0 1 0")),
        ("opposite sign", negative, example.replace("result -", "result +")),
        ("nonminimal reachable", negative, example.replace("result - 0 1", "result + 1 0")
            .replace("transporter - 1 0", "transporter + 0 1")),
        ("bad result label", negative, example.replace("result - 0 1", "result - 0 2")),
        ("foreign transporter", negative, example.replace("transporter -", "transporter +")
            .replace("result -", "result +")),
        ("wrong transport", negative, example.replace("transporter - 1 0", "transporter - 0 1")),
        ("duplicate position", negative, example.replace("transporter - 1 0", "transporter - 1 1")),
        ("duplicate label", negative, example.replace("1 0 0 1", "1 0 0 0")),
        ("illegal sign", negative, example.replace("transporter -", "transporter 0")),
        ("premature collapse", negative, example.split("search")[0] + "search 1 leaf"),
        ("empty proof", negative, example.split("search")[0] + "search 0"),
        ("orphan", negative, example.replace("search 3", "search 4") + "leaf"),
        ("unknown rule", negative, example.replace("leaf", "stop")),
        ("missing subtree", negative, example.replace("search 3", "search 2").replace("leaf", "")),
        ("child overflow", negative, implicit.replace("split 1 1", "split 1 2")),
        ("repeated child", negative, example.replace("split 2 0 1", "split 2 1 1")),
        ("failed implicit prune", negative, implicit.replace("split 1 1", "split 1 0")),
        ("pruned tie", negative, example.replace("leaf", "prune")),
        ("split terminal", negative, example.replace("leaf", "split 0 0")),
        ("false reuse", negative, example.replace("leaf", "reuse 1")),
        ("caller substitution", Action((0, 1), 2, negative.generators), example),
        ("invalid caller", Action((0, 2), 2, negative.generators), example),
        ("missing odd fixer", odd, hidden.replace(f"fixers 1 -\nstabiliser {swap}",
                                                   f"fixers 0\nstabiliser {trivial}")
            .replace("result 0", "result +")),
        ("missing sign point", odd, hidden.replace(swap, trivial, 1)),
        ("omitted stabiliser level", equal, zero.replace(f"stabiliser {swap}", f"stabiliser {trivial}")),
        ("malformed fixer", equal, zero.replace("fixers 1 - 1 0", "fixers 1 - 0 0")),
        ("foreign even fixer", equal, zero.replace("fixers 1 -", "fixers 1 +")
            .replace("result 0", "result +")),
        ("cyclic reuse", equal, reuse.replace("reuse 1", "reuse 2")),
        ("wrong depth", equal, reuse.replace("reuse 1", "reuse 0")),
        ("forward reuse", equal, reuse.replace("leaf", "reuse 2")),
        ("nonexistent parent", equal, zero.replace("split 1 0 1 0 0", "split 1 0 1 1 0")),
        ("nonexistent fixer", equal, zero.replace("split 1 0 1 0 0", "split 1 0 1 0 1")),
        ("transfer leaves residual group", pair, double.replace("split 1 0 1 0 1", "split 1 0 1 0 2")),
        ("wrong residual prefix", pair, double.replace("2 1 1 0 0", "2 2 1 0 0", 1)),
        ("missing Schreier correction", pair, double.replace("levels 2\n0 2 1 0 1\n2 1 1 0 0",
                                                            "levels 1\n0 2 1 0 1", 1)),
    ]
    for case, a, proof in bad:
        inp.write_text(action_text(a), encoding="ascii")
        out.write_text(proof, encoding="utf-8")
        rejected(case, run(case, checker, inp, out), b"canon-check: ")
    return len(positives), len(bad)


def descending(n: int) -> Action:
    """Full symmetric group by adjacent swaps, trivial unsigned stabiliser."""
    identity = tuple(range(n))
    generators = []
    for i in range(n - 1):
        p = list(identity)
        p[i], p[i+1] = p[i+1], p[i]
        generators.append(Generator(False, tuple(p), identity))
    return Action(identity[::-1], n, tuple(generators))


def structured(producer: Path, checker: Path, inp: Path, out: Path) -> None:
    negative = ROOT / "examples/negative.action"
    rejected("negative one below", run("negative", producer, negative, "2"),
             b"canon-coset: ", b"node budget")
    result = run("negative", producer, negative, "3")
    require(result.returncode == 0, "negative exact budget")
    accepted("negative exact", checker, read_example(negative), result.stdout.decode("ascii"), inp, out)
    n = 20
    inp.write_text(action_text(descending(n)), encoding="ascii")
    result = run("descending", producer, inp, str(n*n))
    require(result.returncode == 0 and not result.stderr, f"descending producer: {result}")
    out.write_bytes(result.stdout)
    expected = (f"verified + {list(range(n))} (group {factorial(n)}, stabiliser 1, "
                f"{factorial(n)} unsigned states)\n").encode()
    got = run("descending", checker, inp, out)
    require(got.returncode == 0 and got.stdout == expected and not got.stderr, f"descending: {got}")
    print(f"Passed exact-budget regression and S{n} replay ({len(result.stdout)} proof bytes).")


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("producer", nargs="?", type=Path, default=ROOT / "target/debug/canon-coset")
    parser.add_argument("checker", nargs="?", type=Path, default=ROOT / "lean/.lake/build/bin/canon-check")
    parser.add_argument("--hand-only", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="canon-coset-") as work:
        inp, out = Path(work) / "in.action", Path(work) / "out.coset"
        yes, no = hand_cases(args.checker, inp, out)
        print(f"Passed {yes} hand-built coset proofs and {no} rejections.")
        if args.hand_only:
            return
        cases = list(small_actions())
        for name in ("sunset", "negative", "antisymmetric"):
            cases.append((name, read_example(ROOT / f"examples/{name}.action")))
        for case, a in cases:
            inp.write_text(action_text(a), encoding="ascii")
            result = run(case, args.producer, inp, "100000")
            require(result.returncode == 0 and not result.stderr, f"{case}: producer failed: {result}")
            proof = result.stdout.decode("ascii")
            accepted(case, args.checker, a, proof, inp, out)
            sign = proof.split("result")[1].split()[0]
            out.write_text(proof.replace(f"result {sign}", f"result {'+' if sign != '+' else '-'}"),
                           encoding="ascii")
            rejected(case, run(case, args.checker, inp, out), b"canon-check: ")
            failure = run(case, args.producer, inp, "0")
            require(failure.returncode == 1 and not failure.stdout, f"{case}: budget leak: {failure}")
        print(f"Passed {len(cases)} Rust to Lean coset checks, subgroup oracles, "
              "mutated signs and zero-budget failures.")
        structured(args.producer, args.checker, inp, out)


if __name__ == "__main__":
    main()
