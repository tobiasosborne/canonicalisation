"""Exercise the independent Lean reader, including malformed and incomplete streams."""

import argparse
import subprocess
from pathlib import Path


def marks(producer, checker):
    """The input is a separate argument, never read back from the answer."""
    def check(problem, claim, valid):
        result = subprocess.run(
            [checker, "--mark", problem], input=claim, capture_output=True, check=False
        )
        if valid:
            if result.returncode or result.stdout != b"verified marked QED class\n":
                raise RuntimeError((problem, claim, result))
        elif result.returncode != 1 or not result.stderr.startswith(b"canon-qed-check:"):
            raise RuntimeError(("expected marked rejection", problem, claim, result))

    def solve(problem):
        claim = subprocess.check_output([producer, "--mark", problem])
        check(problem, claim, True)
        return claim

    base = "|1 2 3 0|2 3 0 1|"
    problem = base + "1 1 3"
    claim = solve(problem)
    expected = b"|1 2 3 0|2 3 0 1|0 1 2 3|0 1 2 3|4 3 1 1|||4|1 0 2|1 2 3 0|0 2|2 1\n"
    if claim != expected:
        raise RuntimeError("marked certificate differs from the four-vertex calculation")

    def change(**edits):
        fields = claim.rstrip(b"\n").split(b"|")
        for index, value in edits.items():
            fields[int(index[1:])] = value
        check(problem, b"|".join(fields) + b"\n", False)

    change(f3=b"1 2 3 0")  # later unmarked tie
    change(f5=b"4 3 0 1")  # Wick minus removed
    change(f9=b"1 0 1")  # unattained
    change(f9=b"1 1 3", f10=b"0 1 2 3")  # attained but not least
    change(f9=b"1 2 0")  # reversed representative photon
    change(f10=b"0 1 2 3")  # graph map outside the marked coset
    change(f10=b"3 0 1 2")  # later minimiser
    change(f10=b"3 0 1 2", f5=b"4 3 0 1", f12=b"2 0")
    change(f11=b"0", f12=b"4 1")  # consistent quotient by a proper subgroup
    change(f11=b"2 0")
    change(f11=b"0 1")
    change(f12=b"1 1")
    change(f12=b"2 0")  # different coefficient
    for bad in [claim + claim, claim + b"\n", b"", claim[:-4], b"bad\n"]:
        check(problem, bad, False)
    # A different valid graph of the same size, with the same marked photon.
    check("|1 0 3 2|2 3 0 1|1 1 3", claim, False)
    check("|3 0 1 2|2 3 0 1|1 1 3", claim, False)  # isomorphic, differently numbered
    check(base + "1 0 2", claim, False)
    mixed = solve(base + "1 1 3 0 3 0")
    check(base + "0 3 0 1 1 3", mixed, True)
    for invalid in [
        base + "1 3 1", base + "0 1 0", base + "1 1 3 1 1 3", base + "2 1 3",
        base + "1 1", base + "1 1 4", "0|1 2|1 0|0 1 2", "|0|1|1 0 1",
        "|0 1|2 3|", base + "1  1 3",
    ]:
        check(invalid, claim, False)
        result = subprocess.run([producer, "--mark", invalid], capture_output=True, check=False)
        if result.returncode == 0 or result.stdout:
            raise RuntimeError(("producer accepted invalid mark", invalid, result))

    # Mixed species, a setwise interchange, a noncanonical input, a tadpole,
    # parallel arrows in both directions, a nonabelian group and pinned legs.
    for other in [
        base, base + "1 0 2 1 1 3",
        "|2 3 1 0|2 3 0 1|0 3 0", "|0|1|0 0 0",
        "|1 0|1 0|0 1 0", "|1 0|1 0|0 0 1 0 1 0 1 0 1",
        "|1 2 0 5 3 4|3 4 5 0 1 2|1 1 4 1 0 3", "0|1 2|1 0|0 0 1",
        "0 1|3 2|1 0|1 0 1",
    ]:
        solve(other)
    print("QED marked input, key, witness, roots, multiplicity and signs passed")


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
    marks(args.producer, args.checker)

    def check(spec, data, valid=True, reason=None):
        result = subprocess.run(
            [args.checker, *map(str, spec)], input=data, capture_output=True, check=False
        )
        if valid:
            expected = f"verified {spec[-1]} distinct QED classes\n".encode()
            if result.returncode or result.stdout != expected:
                raise RuntimeError((spec, result.returncode, result.stdout, result.stderr))
        elif result.returncode != 1 or not result.stderr.startswith(b"canon-qed-check:"):
            raise RuntimeError(("expected rejection", spec, result))
        elif reason and result.stderr != f"canon-qed-check: {reason}\n".encode():
            raise RuntimeError(("wrong rejection", spec, reason, result))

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
    replay(0, 1, 1, "proper", "one-even", 0)
    replay(0, 4, 2, "proper", "one-even", 60)
    replay(0, 4, 3, "proper", "none", 0)
    full = replay(0, 4, 3, "proper", "even", 744).splitlines()
    single = [0, 4, 3, "proper", "one-even", 630]
    data = replay(*single)
    chosen = data.splitlines()
    check([0, 4, 3, "connected", "one", 630], data)
    # Records have no ordinal field. Close the gap and lower the caller's
    # count too, so only the independently proved bound detects the omission.
    shortened = b"\n".join(chosen[:314] + chosen[315:]) + b"\n"
    for rule in ("one", "one-even"):
        check([0, 4, 3, "proper", rule, 629], shortened, False,
              "incomplete one-cycle replay: expected 630 classes, got 629")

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
