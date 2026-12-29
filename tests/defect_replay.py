"""Check Rust and Lean independently on the same defect-v1 transcripts.

Use --million to include the full one-million-strand calculation.
Run from the root with cargo and lake on PATH.
"""

import argparse
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RUST = ["cargo", "run", "--quiet", "--locked", "--example", "defect", "--"]
LEAN = [str(ROOT / "lean/.lake/build/bin/canon-defect-check")]


def check(text: str, expected: str | None) -> None:
    for root, command in [(ROOT, RUST + ["--check"]), (ROOT / "lean", LEAN)]:
        result = subprocess.run(
            command, cwd=root, input=text, capture_output=True, text=True, check=False
        )
        if expected is not None:
            if result.returncode or result.stdout.strip().split(", total charge")[0] != expected:
                raise RuntimeError(f"false rejection, wrong answer or checker error: {result}")
        elif result.returncode != 1 or not any(
            result.stderr.startswith(prefix) for prefix in ("invalid defect trace", "Error: ")
        ):
            raise RuntimeError(f"accepted a mutation or checker error: {result}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--million", action="store_true")
    parser.add_argument("--producer", type=Path, help="already built defect example")
    args = parser.parse_args()
    if args.producer:
        RUST[:] = [str(args.producer.resolve())]
    subprocess.run(["lake", "build", "canon-defect-check"], cwd=ROOT / "lean", check=True)
    # Independent calibration. Crossing 1 produces equal amplitudes in magnitude.
    # Selecting the fermion on the first pair forces it on the other one.
    known = "defect-v1 4 + + + - 2\n0 0\n+ 1\nm 0 1 1 1\nfinal 1\n0 1 1\n2 3 1\n"
    check(known, "verified 4 defects, 2 operations, probability 2^-1")
    # Keep well-formed alternatives wherever possible. Changing a fair outcome
    # without changing the final matching is a false certificate.
    mutations = [
        ("+ 1\n", "+ 3\n"),
        ("+ 1\n", "+ 0\n"),
        ("m 0 1 1 1", "m 0 1 0 1"),
        ("m 0 1 1 1\nfinal 1", "m 0 1 1 0\nfinal 0"),
        ("m 0 1 1 1", "m 1 0 1 1"),
        ("m 0 1 1 1", "m 0 0 1 1"),
        ("final 1", "final 2"),
        ("2 3 1", "2 3 0"),
        ("2 3 1", "0 1 1"),
        ("2 3 1", ""),
        ("2 3 1", "2 3 1\nextra"),
        ("+ 1\n", "+1\n"),
        ("defect-v1 4", "defect-v1 5"),
    ]
    for before, after in mutations:
        if known.count(before) != 1:
            raise RuntimeError(f"mutation is not unique: {before!r}")
        check(known.replace(before, after), None)
    print(f"Rust and Lean accepted the calibration and rejected {len(mutations)} mutations.")
    # A single exchange leaves the even-distance signs exposed. Reversing
    # chirality changes both, whereas κ and s_e are invisible on these rays.
    sign = "defect-v1 4 + + + + 1\n0 0\n+ 1\nfinal 0\n0 2 1\n1 3 0\n"
    check(sign, "verified 4 defects, 1 operations, probability 1")
    check(sign.replace("+ + + +", "- - + +"), "verified 4 defects, 1 operations, probability 1")
    check(sign.replace("+ + + +", "+ + - +"), None)
    sizes = [(8, 19, 5), (10_000, 8138, 2504)]
    if args.million:
        sizes.append((1_000_000, 812513, 250004))
    for n, steps, halves in sizes:
        trace = subprocess.check_output(RUST + ["--trace", str(n), "13"], text=True, cwd=ROOT)
        answer = f"verified {n} defects, {steps} operations, probability 2^-{halves}"
        check(trace, answer)
        print(f"Rust and Lean both {answer}.")


if __name__ == "__main__":
    main()
