"""Run with python3 tests/roundtrip.py [PRODUCER CHECKER] using existing binaries."""

import argparse
from collections.abc import Iterator
from itertools import product
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import NamedTuple


ROOT = Path(__file__).resolve().parents[1]
Word = tuple[int, ...]


class Generator(NamedTuple):
    negative: bool
    positions: Word
    labels: Word


class Action(NamedTuple):
    word: Word
    alphabet: int
    generators: tuple[Generator, ...]


class TestFailure(Exception):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise TestFailure(message)


def run(case: str, *args: Path | str) -> subprocess.CompletedProcess[bytes]:
    try:
        return subprocess.run(args, capture_output=True, timeout=5)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise TestFailure(f"{case}: {error}") from error


def rejected(case: str, result: subprocess.CompletedProcess[bytes], prefix: bytes,
             reason: bytes = b"") -> None:
    require(
        result.returncode == 1 and not result.stdout
        and result.stderr.startswith(prefix) and reason in result.stderr,
        f"{case}: expected a clean rejection ({prefix + reason!r}), got {result}",
    )


def checker_accepts(case: str, result: subprocess.CompletedProcess[bytes],
                    sign: str, image: Word, count: int) -> None:
    expected = f"verified {sign} {list(image)} ({count} signed states)\n".encode()
    require(
        result.returncode == 0 and result.stdout == expected and not result.stderr,
        f"{case}: expected {expected!r}, got {result}",
    )


def compose(left: Word, right: Word) -> Word:
    return tuple(left[index] for index in right)


def oracle(action: Action) -> tuple[str, Word, int]:
    identity = Generator(False, tuple(range(len(action.word))), tuple(range(action.alphabet)))
    group = {identity}
    pending = [identity]
    while pending:
        element = pending.pop()
        for generator in action.generators:
            # Applying the generator next gives p ∘ p_g on positions and q_g ∘ q on labels.
            combined = Generator(
                element.negative ^ generator.negative,
                compose(element.positions, generator.positions),
                compose(generator.labels, element.labels),
            )
            if combined not in group:
                group.add(combined)
                pending.append(combined)

    states = {
        (tuple(labels[action.word[index]] for index in positions), negative)
        for negative, positions, labels in group
    }
    image = min(word for word, _ in states)
    if (image, False) not in states:
        sign = "-"
    elif (image, True) in states:
        sign = "0"
    else:
        sign = "+"
    return sign, image, len(states)


def line(*fields: object) -> str:
    return " ".join(map(str, fields)) + "\n"


def action_text(action: Action) -> str:
    source = line("action-v1", len(action.word), action.alphabet, len(action.generators))
    if action.word:
        source += line(*action.word)
    return source + "".join(
        line("-" if negative else "+", *positions, *labels)
        for negative, positions, labels in action.generators
    )


def read_example(path: Path) -> Action:
    tokens = iter(path.read_text(encoding="ascii").split())

    def indices(count: int) -> Word:
        return tuple(int(next(tokens)) for _ in range(count))

    require(next(tokens) == "action-v1", f"{path}: expected an action-v1 example")
    n, m, count = indices(3)
    word = indices(n)
    generators = []
    for _ in range(count):
        sign = next(tokens)
        require(sign in ("+", "-"), f"{path}: invalid generator sign {sign!r}")
        generators.append(Generator(sign == "-", indices(n), indices(m)))
    require(next(tokens, None) is None, f"{path}: trailing tokens in example")
    return Action(word, m, tuple(generators))


def small_actions() -> Iterator[tuple[str, Action]]:
    yield "empty without generators", Action((), 0, ())
    yield "empty with odd identity", Action((), 0, (Generator(True, (), ()),))
    yield "nonempty without generators", Action((1, 0), 2, ())
    yield "repeated labels with odd identity", Action(
        (2, 2, 0), 3, (Generator(True, (0, 1, 2), (0, 1, 2)),)
    )
    yield "signed noncommuting position and label permutations", Action(
        (3, 2, 3, 1),
        4,
        (
            Generator(True, (1, 0, 2, 3), (0, 2, 1, 3)),
            Generator(False, (0, 2, 3, 1), (1, 2, 0, 3)),
        ),
    )
    yield "negative minimum discovered first in a zero case", Action(
        (1, 0),
        2,
        (Generator(True, (1, 0), (0, 1)), Generator(True, (0, 1), (0, 1))),
    )

    rng = random.Random(20261227)
    for n, m in product(range(5), repeat=2):
        if n and not m:
            continue
        for case in range(4):
            word = tuple(rng.randrange(m) for _ in range(n))
            generators = tuple(
                Generator(
                    bool(rng.randrange(2)),
                    tuple(rng.sample(range(n), n)),
                    tuple(rng.sample(range(m), m)),
                )
                for _ in range(case)
            )
            yield f"seeded n={n} m={m} case={case}", Action(word, m, generators)


def round_trip(case: str, action: Action, input_path: Path, proof_path: Path,
               producer: Path, checker: Path) -> None:
    sign, image, count = oracle(action)
    result = run(case, producer, input_path, str(count))
    require(result.returncode == 0 and not result.stderr, f"{case}: producer failed: {result}")
    tokens = result.stdout.split()
    header = line("orbit-v1", count - 1).encode().split()
    claim = line("result", sign, *image).encode().split()
    claim_at = len(header) + 2 * (count - 1)
    require(
        tokens[:2] == header and tokens[claim_at:claim_at + len(claim)] == claim,
        f"{case}: expected producer header {header!r} and claim {claim!r}, got {result.stdout!r}",
    )
    proof_path.write_bytes(result.stdout)
    checker_accepts(case, run(case, checker, input_path, proof_path), sign, image, count)
    rejected(f"{case} one below budget", run(case, producer, input_path, str(count - 1)),
             b"canon: ", b"state budget")


def check_certificates(checker: Path, input_path: Path, proof_path: Path) -> tuple[int, int]:
    def check(case: str, action: str, proof: str) -> subprocess.CompletedProcess[bytes]:
        input_path.write_bytes(action.encode())
        proof_path.write_bytes(proof.encode())
        return run(case, checker, input_path, proof_path)

    empty = "action-v1 0 0 0\n"
    empty_proof = "orbit-v1 0\nresult +\nword 0\n"
    cycle = "action-v1 3 3 2\n2 0 1\n+ 1 2 0 0 1 2\n+ 2 0 1 0 1 2\n"
    # Generator 1 reaches the last state in one step. The certificate uses two.
    tree = "orbit-v1 2\n0 0\n1 0\n"
    claim = "result + 0 1 2\nword 1 0\n"
    zero = "action-v1 1 1 1\n0\n- 0 0\n"
    zero_primary = "orbit-v1 1\n0 0\nresult 0 0\nword 0\n"
    zero_proof = zero_primary + "opposite 1 0\n"
    spaced_empty = " \taction-v1\f0 0\t0\r\n"
    spaced_proof = empty_proof.replace(" ", "\t\f").replace("\n", "\r\n")
    accepted = [
        ("non-BFS tree and non-shortest witness", cycle,
         tree + "result + 0 1 2\nword 4 0 0 0 0\n", "+", (0, 1, 2), 3),
        ("zero certificate", zero, zero_proof, "0", (0,), 2),
        ("protocol whitespace", spaced_empty, spaced_proof, "+", (), 1),
    ]
    for case, action, proof, sign, image, count in accepted:
        checker_accepts(case, check(case, action, proof), sign, image, count)

    huge = 10**30
    malformed = [
        ("wrong action header", empty.replace("v1", "v2"), empty_proof),
        ("wrong proof header", empty, empty_proof.replace("v1", "v2")),
        ("invalid decimal count", "action-v1 0 0 0_0", empty_proof),
        ("non-ASCII count", "action-v1 0 0 ０", empty_proof),
        ("invalid generator sign", "action-v1 0 0 1 0", empty_proof),
        ("invalid result sign", empty, empty_proof.replace("+", "?")),
        ("too many declared generators", "action-v1 0 0 2 +", empty_proof),
        ("too few declared edges", cycle, "orbit-v1 1\n0 0\n1 0\n" + claim),
        ("too many declared edges", cycle, "orbit-v1 3\n0 0\n1 0\n" + claim),
        ("oversized word length", f"action-v1 {huge} 1 0 0", empty_proof),
        ("oversized alphabet", f"action-v1 0 {huge} 1 + 0", empty_proof),
        ("oversized generator count", f"action-v1 0 0 {huge} +", empty_proof),
        ("oversized edge count", empty, f"orbit-v1 {huge} 0"),
        ("oversized path length", empty, f"orbit-v1 0 result + word {huge}"),
        ("truncated permutation", zero.rsplit(" ", 1)[0], zero_proof),
        ("truncated witness", cycle, tree + "result + 0 1 2\nword 2 0"),
        ("missing opposite word", zero, zero_primary),
        ("trailing action token", empty + "extra", empty_proof),
        ("trailing proof token", empty, empty_proof + "extra"),
        ("nonbreaking space in action", empty.replace(" ", "\u00a0", 1), empty_proof),
        ("vertical tab in proof", empty, empty_proof.replace(" ", "\v", 1)),
    ]
    for case, action, proof in malformed:
        rejected(case, check(case, action, proof), b"canon-check: ")

    invalid = [
        ("input label outside alphabet", "action-v1 1 1 0 1", "orbit-v1 0 result + 1 word 0"),
        ("duplicate position", "action-v1 2 1 1 0 0 + 0 0 0", "orbit-v1 0 result + 0 0 word 0"),
        ("duplicate label", "action-v1 1 2 1 0 + 0 0 0", "orbit-v1 0 result + 0 word 0"),
        ("duplicate discovery", cycle, "orbit-v1 3\n0 0\n1 0\n2 0\n" + claim),
        ("forward parent", cycle, "orbit-v1 2\n2 0\n0 0\n" + claim),
        ("unknown discovery generator", cycle, "orbit-v1 2\n0 0\n1 2\n" + claim),
        ("unknown witness generator", cycle, tree + "result + 0 1 2\nword 1 2\n"),
        ("incomplete closure", cycle, "orbit-v1 1\n0 0\n" + claim),
        ("wrong sign with a valid positive witness", zero, "orbit-v1 1\n0 0\nresult + 0\nword 0\n"),
        ("incorrect witness path", cycle, tree + "result + 0 1 2\nword 1 1\n"),
        ("non-minimal reachable image", cycle, tree + "result + 1 2 0\nword 1 1\n"),
        ("opposite word has positive sign", zero, zero_primary + "opposite 0\n"),
    ]
    for case, action, proof in invalid:
        rejected(case, check(case, action, proof), b"canon-check: ", b"verification failed")
    return len(accepted), len(malformed) + len(invalid)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", nargs="*", type=Path, metavar="BINARY")
    args = parser.parse_args()
    if len(args.binaries) not in (0, 2):
        parser.error("supply both binary paths or neither")
    binaries = args.binaries or (
        ROOT / "target/debug/canon", ROOT / "lean/.lake/build/bin/canon-check",
    )
    producer, checker = (path.resolve() for path in binaries)
    try:
        with TemporaryDirectory(prefix="canon-roundtrip-") as directory:
            input_path = Path(directory) / "input.action"
            proof_path = Path(directory) / "proof.orbit"
            examples = ("antisymmetric.action", "negative.action", "sunset.action")
            for name in examples:
                path = ROOT / "examples" / name
                round_trip(name, read_example(path), path, proof_path, producer, checker)
            actions = list(small_actions())
            for case, action in actions:
                input_path.write_text(action_text(action), encoding="ascii")
                round_trip(case, action, input_path, proof_path, producer, checker)
            acceptances, rejections = check_certificates(checker, input_path, proof_path)
    except (OSError, TestFailure, ValueError, RuntimeError) as error:
        print(f"roundtrip: {error}", file=sys.stderr)
        return 1
    print(f"Passed {len(examples) + len(actions)} round trips ({len(examples)} examples, "
          f"{len(actions)} generated), each with an exact-budget success and a one-below failure, "
          f"plus {acceptances} checker acceptances and {rejections} checker rejections.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
