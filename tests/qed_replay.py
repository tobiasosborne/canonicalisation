"""Exercise the independent Lean reader, including malformed and incomplete streams."""

import argparse
import subprocess
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--full", action="store_true", help="also replay 10,584 four-loop rows")
    args = parser.parse_args()

    def check(spec, data, valid=True):
        result = subprocess.run(
            [args.checker, *map(str, spec)], input=data, capture_output=True, check=False
        )
        if valid:
            expected = f"verified {spec[-1]} distinct QED classes\n".encode()
            if result.returncode or result.stdout != expected:
                raise RuntimeError((spec, result.returncode, result.stdout, result.stderr))
        elif result.returncode != 1 or not result.stderr.startswith(b"canon-qed-check:"):
            raise RuntimeError(("expected rejection", spec, result))

    def replay(f, p, loops, kind, cycles, total):
        flags = ["--proper"] if kind == "proper" else []
        flags += {"all": [], "even": ["--furry"], "none": ["--quenched"]}[cycles]
        data = subprocess.check_output(
            [args.producer, str(f), str(p), str(loops), *flags, "--certify"]
        )
        check([f, p, loops, kind, cycles, total], data)
        return data

    # Tree-level Bhabha. Changing the sinks changes the exchange sign.
    tree = [2, 0, 0, "connected", "all", 2]
    first = b"0 1|2 3|1 0|0 1|2 3|1 0|0 1|0|1 0 0 0|0 1|1 1|\n"
    second = b"0 1|3 2|1 0|0 1|3 2|1 0|0 1|0|1 0 1 0|1 0|1 1|\n"
    expected = first + second
    if replay(*tree) != expected:
        raise RuntimeError("tree certificate differs from the hand calculation")
    check(tree, second + first)
    renumbered = b"1 0|3 2|1 0|0 1|2 3|1 0|1 0|0|1 0 0 0|0 1|1 1|\n"
    check(tree, second + renumbered)
    check(tree, first + renumbered, False)
    for corrupt in [
        first, expected + first, first + first, b"", b"\n" + expected,
        first.replace(b"|2 3|", b"|2 2|", 1) + second,
        first.replace(b"|0 1|0|1 0", b"|1 0|0|1 0") + second,
        first.replace(b"1 0 0 0", b"2 0 0 0") + second,
        first.replace(b"1 0 0 0", b"1 0 1 0") + second,
        first.replace(b"1 0 0 0", b"1 0 0 1") + second,
        first.replace(b"|1 1|", b"|2 1|") + second,
        first.replace(b"|1 1|", b"|1 1|2") + second,
        first.replace(b"|0|", b"|1|") + second, expected + b"bad\n",
    ]:
        check(tree, corrupt, False)
    check([2, 0, 0, "proper", "all", 2], expected, False)
    check([2, 0, 1, "connected", "all", 2], expected, False)
    check([1, 2, 0, "connected", "all", 2], expected, False)
    vacuum = replay(0, 0, 2, "connected", "all", 2)
    check([0, 0, 2, "connected", "even", 2], vacuum, False)
    check([0, 0, 2, "connected", "all", 2], vacuum.replace(b"2 2 1 1", b"1 2 1 1"), False)
    replay(1, 0, 0, "connected", "all", 0)
    replay(0, 4, 1, "proper", "even", 6)
    replay(2, 0, 2, "connected", "all", 330)
    replay(1, 2, 1, "connected", "none", 12)
    replay(1, 1, 3, "proper", "even", 72)
    replay(1, 2, 3, "proper", "all", 600)
    if args.full:
        replay(1, 2, 4, "proper", "all", 10584)
    print("QED replay, cuts, cardinality and adversarial mutations passed")


if __name__ == "__main__":
    main()
