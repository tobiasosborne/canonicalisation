"""Exercise the independent Lean reader, including malformed and incomplete streams."""

import argparse
import subprocess
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--full", action="store_true", help="also replay 10,584 four-loop rows")
    parser.add_argument(
        "--coverage", action="store_true",
        help="also replay all 63,540 connected rows and compare both 1PI slices",
    )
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
        flags += {
            "all": [], "even": ["--furry"], "none": ["--quenched"],
            "one": ["--one-cycle"], "one-even": ["--one-cycle", "--furry"],
        }[cycles]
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

    # One cycle is independent of its parity and differs from quenched.
    odd = replay(0, 1, 1, "proper", "one", 1)
    check([0, 1, 1, "proper", "one-even", 1], odd, False)
    check([0, 1, 1, "proper", "none", 1], odd, False)
    replay(0, 4, 2, "proper", "one-even", 60)
    replay(0, 4, 3, "proper", "none", 0)
    full = replay(0, 4, 3, "proper", "even", 744).splitlines()
    single = [0, 4, 3, "proper", "one-even", 630]
    chosen = replay(*single).splitlines()

    def keys_of(rows):
        return sorted(tuple(line.split(b"|")[3:6]) for line in rows)

    if keys_of(chosen) != keys_of(line for line in full if line.split(b"|")[11] == b"8"):
        raise RuntimeError("single-cycle stream differs from the verified eight-cycle slice")
    # Replace just one row by a perfectly valid, distinct, two-cycle class.
    # The same count and all other cuts still pass.
    double = next(line for line in full if len(line.split(b"|")[11].split()) == 2)
    substituted = b"\n".join([double, *chosen[1:]]) + b"\n"
    check([0, 4, 3, "proper", "even", 630], substituted)
    check(single, substituted, False)
    print("630 one-cycle classes agree with the 744-row even stream, substitution rejected")

    if args.full or args.coverage:
        proper = replay(1, 2, 4, "proper", "all", 10584)
    if args.coverage:
        # All three streams have already passed the independent Lean checks
        # before their fields are used. Compare canonical tables, not labels
        # chosen by the producer or their hashes.
        connected = replay(1, 2, 4, "connected", "all", 63540)
        even = replay(1, 2, 4, "proper", "even", 7608)

        def keys(data, cut=False, furry=False):
            for record in data.splitlines():
                fields = record.split(b"|")
                if cut and fields[8].split()[3] != b"1":
                    continue
                if furry and any(int(k) % 2 for k in fields[11].split()):
                    continue
                yield tuple(fields[3:6])

        for data, furry, count in [(proper, False, 10584), (even, True, 7608)]:
            retained = list(keys(connected, cut=True, furry=furry))
            if len(retained) != count or sorted(keys(data)) != sorted(retained):
                raise RuntimeError(("four-loop slice mismatch", furry, len(retained)))
        print("63,540 connected classes cover both 1PI streams (10,584 and 7,608)")
    print("QED replay, cuts, cardinality and adversarial mutations passed")


if __name__ == "__main__":
    main()
