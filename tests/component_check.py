"""Direct network-v1 to Lean replay, including attacks with valid local proofs."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from components_replay import mutations
from roundtrip import rejected, require, run


def identity(word, labels):
    fields = (*range(len(word)), *range(labels))
    return ("coset-v1 group program 0 strong 0 levels 0 fixers 0 "
            "stabiliser program 0 strong 0 levels 0 "
            f"result + {' '.join(map(str,word))} transporter + {' '.join(map(str,fields))} search 1 leaf\n")


def main():
    parser = ArgumentParser()
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        folder = Path(work)
        subprocess.run([args.producer, "--cases", folder], check=True)
        problems = sorted(folder.glob("*.network"))
        inp = folder / "test.network"
        cert = folder / "test.components"
        signs, failures = Counter(), Counter()

        def replay(text, evidence):
            inp.write_text(text)
            cert.write_text(evidence)
            return run("network replay", args.checker, inp, cert)

        def refuse(name, text, evidence):
            rejected(name, replay(text, evidence), b"canon-components-check:")
            failures[name] += 1

        def accept(name, text, evidence, expected):
            result = replay(text, evidence)
            require(result.returncode == 0 and not result.stderr and result.stdout == expected,
                    f"{name}: expected {expected!r}, got {result}")
            signs[result.stdout.split()[1].decode()] += 1

        for case in problems:
            text = case.read_text()
            evidence = case.with_suffix('.components').read_text()
            expected = case.with_suffix('.answer').read_bytes()
            accept(case.name, text, evidence, expected)
            for name, damaged, proof in mutations(text, evidence):
                if name in ("factors swapped", "rewired problem"):
                    # Some changes are genuine symmetries.
                    outcome = replay(damaged, proof)
                    if outcome.returncode == 0:
                        require(name == "factors swapped" and outcome.stdout == expected,
                                f"{case.name}: accepted {name} with a different result")
                        continue
                    rejected(name, outcome, b"canon-components-check:")
                    failures[name] += 1
                else:
                    refuse(name, damaged, proof)
        require(len(problems) >= 120 and len(signs) == 3, "missing seeded coverage")

        # Two identical odd single-leg pieces. An exchange changes sign and moves legs.
        net = ("network-v1 1 2 2 free types 1 0 kind 1 - 0 0 "
               "factors 0 0 marks 0 ends 0 word 2 3")
        unmarked = "class 1 0 0 1 0\n" + 2 * identity([1],3)
        marked = "class 1 0 0 1 1 0\n" + 2 * identity([1,3],4)
        one = ("components-v1 1 1 2 move 0 0\n" + unmarked +
               "component 0 0 0\ncomponent 0 1 0\n")
        accept("odd open exchange", net, one,
               b"verified alternating 2 components in 1 classes\nsymmetries 1 * 1^2 * 2!\nkernel 1 * 1^2\n")
        split = ("components-v1 1 2 2 move 0 0\n" + unmarked + marked +
                 "component 0 0 0\ncomponent 1 1 0\n")
        # All local certificates check. Inventing an all-zero mark block
        # would split an isomorphism class and lose an odd exchange.
        refuse("spurious end ranks",net,split)
        accept("actual end mark",net.replace("ends 0", "ends 1 1 9"),split,
               b"verified trivial 2 components in 2 classes\nsymmetries 1 * 1^1 * 1! * 1^1 * 1!\nkernel 1 * 1^1 * 1^1\n")
        refuse("duplicate class",net,split.replace(marked,unmarked))
        refuse("unused class",net,split.replace("component 1 1 0","component 0 1 0"))
        refuse("changed incidence",net.replace("2 3","3 3"),one)
        refuse("missing pin proof",net,one.replace(identity([1],3),"",1))
        refuse("invalid slot program",net,one.replace("move 0 0","move 0 1 0"))
        refuse("invalid duality",net.replace("types 1 0","types 2 1 1"),one)
        refuse("invalid port type",net.replace("kind 1 - 0 0","kind 1 - 0 1"),one)
        refuse("missing mark",net.replace("ends 0","ends 1 0 1"),one)
        refuse("negative claim",net,one.replace("result +","result -",1))
        refuse("malformed count",net.replace("types 1","types 1_0"),one)
        # Disconnected, but has a valid trivial class proof in the distinct theory.
        disconnected = ("components-v1 1 1 1 move 0 0 class 2 0 0 0 1 2 2 0\n" +
                        identity([2,2],5) + identity([2,3],6) + "component 0 0 0 1 0")
        refuse("disconnected",net.replace("kind 1 -","kind 1 distinct"),disconnected)
        empty = "network-v1 0 0 0 free types 0 factors marks 0 ends 0 word"
        accept("empty",empty,"components-v1 0 0 0",
               b"verified trivial 0 components in 0 classes\nsymmetries 1\nkernel 1\n")
        # All components have the same local proof and distinct pinned names.
        # This exposes accidental quadratic duplicate tests and accidental
        # whole-component permutations in the pointwise kernel.
        n = 4096
        pinned = (f"network-v1 1 {n} {n} pinned types 1 0 kind 1 - 0 0 factors "
                  + "0 " * n + "marks 0 ends 0 word " + " ".join(map(str,range(n,2*n))))
        shared = (f"components-v1 1 1 {n} move 0 0 class 1 0 0 1 0\n" + identity([1],3)
                  + "".join(f"component 0 {i} 0\n" for i in range(n)))
        expected = (f"verified trivial {n} components in 1 classes\nsymmetries 1"
                    + " * 1^1 * 1!" * n + "\nkernel 1" + " * 1^1" * n + "\n")
        accept("many pinned components",pinned,shared,expected.encode())
        print(f"component checker: {sum(signs.values())} accepted {dict(signs)}, "
              f"{sum(failures.values())} rejected across {len(failures)} mutations")


if __name__ == "__main__":
    main()
