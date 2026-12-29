"""Compare canon-tensor with sympy.combinatorics.tensor_can.canonicalize.

    python3 benches/tensor_sympy.py write FOLDER
    python3 benches/tensor_sympy.py time target/release/canon-tensor
    python3 benches/tensor_sympy.py check target/release/canon-tensor

`write` stores each case in several notations for examples/tensor_bench.rs.
`time` measures SymPy on the same inputs and prints CSV. `check` compares
both programs on random small products. Both commands compare the answers and
stop at the first difference that the conventions do not explain.
"""

import argparse
import csv
from collections import Counter
from dataclasses import replace
from pathlib import Path
import random
import signal
import subprocess
import sys
import time

from sympy.combinatorics import Permutation
from sympy.combinatorics.tensor_can import (
    bsgs_direct_product, canonicalize, get_symmetric_group_sgs, riemann_bsgs)

from tensor_cases import PLAIN, RIEMANN, VECTOR, cases, full, matching

INPUTS = 5
SYMMETRY = {"+": 0, "-": 1, "0": None}


def strong_generators(tensor) -> tuple:
    if tensor.moves == RIEMANN.moves:
        return riemann_bsgs
    if tensor.moves:
        return get_symmetric_group_sgs(tensor.rank, int(tensor.moves[0][0]))
    result = get_symmetric_group_sgs(1)
    for _ in range(tensor.rank - 1):
        result = bsgs_direct_product(*result, *get_symmetric_group_sgs(1))
    return result


def arguments(case) -> tuple:
    size = len(case.word)
    return (Permutation(case.word + [size, size + 1]), list(range(case.names, size)),
            SYMMETRY[case.metric],
            *((*strong_generators(tensor), count, int(tensor.odd)) for tensor, count in case.groups))


def signed(answer, size: int) -> tuple:
    """SymPy's result as a sign and a word."""
    if answer == 0:
        return 0, None
    return (1 if answer[-1] == size + 1 else -1), list(answer[:size])


def ours(producer: str, case) -> tuple:
    """The sign and the word of canon-tensor, or None if it runs out of nodes."""
    done = subprocess.run([producer, "--answer", "/dev/stdin", "200000"],
                          input=case.document(), capture_output=True, text=True)
    if done.returncode:
        if "budget" not in done.stderr and "nodes" not in done.stderr:
            raise RuntimeError(f"{case.name}: {done.stderr}")
        return None
    sign, *_ = done.stdout.split()
    return {"+": 1, "-": -1, "0": 0}[sign], list(map(int, done.stdout.split()[-len(case.word):]))


def compare(case, sympy: tuple, own: tuple) -> str:
    """Both must agree on zero, and on everything without names."""
    if (sympy[0] == 0) != (own[0] == 0):
        raise RuntimeError(f"{case.name}: SymPy {sympy}, canon-tensor {own}\n{case.document()}")
    if own[0] == 0:
        return "zero"
    if sympy == own:
        return "same"
    if not case.names or sympy[1] == own[1]:
        raise RuntimeError(f"{case.name}: SymPy {sympy}, canon-tensor {own}\n{case.document()}")
    return "other representative"


def notations(case) -> list:
    rng = random.Random(case.name)
    return [case.rewrite(rng) for _ in range(INPUTS)]


def write(folder: Path) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    for case in cases():
        for number, (rewritten, _) in enumerate(notations(case)):
            (folder / f"{case.name}.{number}.tensor").write_text(rewritten.document())


def expire(*_) -> None:
    raise TimeoutError


def measure(producer: str, limit: int, samples: int, part: int, parts: int) -> None:
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "input", "sample", "ns", "answer"])
    signal.signal(signal.SIGALRM, expire)
    for case in cases()[part::parts]:
        number = sample = spent = 0
        try:
            for number, (rewritten, _) in enumerate(notations(case)):
                call = arguments(rewritten)
                for sample in range(samples):
                    if spent > limit * 10**9:
                        break
                    signal.alarm(limit)
                    start = time.perf_counter_ns()
                    answer = canonicalize(*call)
                    elapsed = time.perf_counter_ns() - start
                    signal.alarm(0)
                    spent += elapsed
                    own = ours(producer, rewritten)
                    verdict = compare(rewritten, signed(answer, len(case.word)), own) if own else "no own answer"
                    writer.writerow([case.name, number, sample, elapsed, verdict])
        except TimeoutError:
            writer.writerow([case.name, number, sample, limit * 10**9, "time limit"])
        sys.stdout.flush()


def check(producer: str, count: int, seed: int) -> None:
    """Random products, each in two notations with known relative sign."""
    rng, verdicts, unstable = random.Random(seed), Counter(), 0
    pool = [VECTOR, PLAIN, RIEMANN, *(full(r, negative) for r in (2, 3, 4, 6) for negative in (False, True))]
    for number in range(count):
        size = 0
        while not 2 <= size <= 16:
            groups = [(replace(tensor, odd=rng.random() < 0.3), rng.randint(1, 3))
                      for tensor in rng.sample(pool, rng.randint(1, 3))]
            size = sum(tensor.rank * copies for tensor, copies in groups)
        names = min(rng.choice([0, 0, 1, 2, 3, 4]), size)
        names += (size - names) % 2
        first = matching(f"random_{number}", groups, rng.random(), names, metric=rng.choice("+-0"))
        second, negative = first.rewrite(rng)
        answers = []
        for case in (first, second):
            sympy, own = signed(canonicalize(*arguments(case)), size), ours(producer, case)
            verdicts["with names" if names else "without names", compare(case, sympy, own)] += 1
            answers.append((sympy, own))
        change = -1 if negative else 1
        (sympy, own), (sympy_again, own_again) = answers
        if own_again != (change * own[0], own[1]):
            raise RuntimeError(f"canon-tensor depends on the notation\n{first.document()}")
        unstable += sympy_again != (change * sympy[0], sympy[1])
    for (names, verdict), total in sorted(verdicts.items()):
        print(f"{names}, {verdict}: {total}")
    print(f"SymPy's result changed with the notation: {unstable} of {count}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    one = commands.add_parser("write")
    one.add_argument("folder", type=Path)
    two = commands.add_parser("time")
    two.add_argument("producer")
    two.add_argument("--limit", type=int, default=20, help="seconds for one call, and for starting another one of a case")
    two.add_argument("--samples", type=int, default=3)
    two.add_argument("--part", type=int, default=0, help="run every PARTS-th case from this one")
    two.add_argument("--parts", type=int, default=1)
    three = commands.add_parser("check")
    three.add_argument("producer")
    three.add_argument("--count", type=int, default=1000)
    three.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    if args.command == "write":
        write(args.folder)
    elif args.command == "time":
        measure(args.producer, args.limit, args.samples, args.part, args.parts)
    else:
        check(args.producer, args.count, args.seed)


if __name__ == "__main__":
    main()
