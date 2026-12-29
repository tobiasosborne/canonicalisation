"""Check the signed relation of SymPy's returned word to a typed input.

Optional external comparison. SymPy supplies neither a stabiliser nor
its own certificate. Every distinct returned representative is checked
by re-rooting the tensor-v1 problem and replaying a second coset proof.
"""

import argparse
from collections import Counter
import csv
from dataclasses import replace
from pathlib import Path
import random
import subprocess
import sys
import tempfile

import sympy
from sympy.combinatorics.tensor_can import canonicalize

from tensor_cases import PLAIN, RIEMANN, VECTOR, cases, full, matching
from tensor_sympy import arguments, notations, signed


def fixtures():
    for case in cases():
        if len(case.word) <= 16:
            for i, (term, _) in enumerate(notations(case)):
                yield replace(term, name=f"{term.name}.{i}")
    # Repeated kinds and free names, so a change of priority between the
    # free labels and the dummy ends can choose a different representative.
    rng = random.Random(14702)
    groups = [
        [(RIEMANN, 2)],
        [(PLAIN, 3)],
        [(full(2, True), 2), (VECTOR, 2)],
        [(RIEMANN, 1), (full(2, False), 2)],
        [(full(3, True), 2), (full(2, True), 1)],
        [(full(3, False), 2), (PLAIN, 2)],
    ]
    for i in range(120):
        chosen = [(replace(t, odd=rng.randrange(4) == 0), n) for t, n in rng.choice(groups)]
        case = matching(f"open_{i}", chosen, rng.getrandbits(64), names=rng.choice([2,4]),
                        metric=rng.choice("+-0"))
        yield case.rewrite(rng)[0]


def verify(producer, checker, term, directory):
    file = directory / "input.tensor"
    proof = directory / "proof.coset"
    file.write_text(term.document())
    raw = subprocess.check_output([producer, file, "200000"], timeout=30)
    proof.write_bytes(raw)
    verified = subprocess.check_output([checker, file, proof], timeout=30)
    fast = subprocess.check_output([producer, "--answer", file, "200000"], timeout=30)
    if verified != b"verified " + fast:
        raise ValueError(f"{term.name}: unchecked fast answer {fast!r}, expected {verified!r}")
    fields = fast.decode().split()
    return ({"+": 1, "-": -1, "0": 0}[fields[0]], list(map(int,fields[-len(term.word):])),
            len(raw))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    outcomes = Counter()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["sympy","name","slots","names","metric","lean_sign","sympy_sign",
                     "result","input_proof_bytes","returned_word_proof_bytes"])
    with tempfile.TemporaryDirectory() as folder:
        def replay(term):
            return verify(args.producer, args.checker, term, Path(folder))

        for case in fixtures():
            n = len(case.word)
            sign, image, size = replay(case)
            other, word = signed(canonicalize(*arguments(case)), n)
            second = 0
            if sign == other == 0:
                outcome = "zero"
            elif sign != 0 and (sign, image) == (other, word):
                outcome = "identical"
            elif sign != 0 and other != 0 and case.names:
                ratio, target, second = replay(replace(case, word=word))
                if target != image or ratio * other != sign:
                    raise ValueError(f"{case.name}: signed transport failed, {(other, word)} {case}")
                outcome = "transported"
            else:
                raise ValueError(f"{case.name}: incompatible results {(sign,image)} vs {(other,word)}")
            writer.writerow([sympy.__version__,case.name,n,case.names,case.metric,sign,other,
                             outcome,size,second])
            outcomes[outcome] += 1
            sys.stdout.flush()
    print(f"SymPy {sympy.__version__}, {dict(outcomes)}", file=sys.stderr)


if __name__ == "__main__":
    main()
