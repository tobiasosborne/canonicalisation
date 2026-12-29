"""Integer-only independent checks of both reference families, without a Furry cut."""

import argparse
import csv
import io
import math
import subprocess
from pathlib import Path


def coefficient(left, right, degree):
    return sum(left[i] * right[degree - i] for i in range(degree + 1))


def flow(lines, flavours, pairs):
    # At zero vertices the sinks are freely permuted. A new named vertex
    # either subdivides a fermion edge or starts a flavoured one-cycle.
    value = math.factorial(lines)
    for vertex in range(2 * pairs):
        value *= lines + vertex + flavours
    result, remainder = divmod(value, (2**pairs) * math.factorial(pairs))
    if remainder:
        raise ArithmeticError("nonintegral vacuum normalisation")
    return result


def scalar(flavours, depth):
    # k indexes internal photons. Bhabha at L loops needs k = L+1.
    n = depth + 2
    vacuum, one, two = [[flow(f, flavours, k) for k in range(n)] for f in range(3)]
    electron = [0] * n
    bhabha = [0] * n
    for k in range(n):
        electron[k] = one[k] - coefficient(electron, vacuum, k)
        separate = 2 * coefficient(electron, one, k)
        bhabha[k] = two[k] - separate - coefficient(bhabha, vacuum, k)

    # C(z) / (1 - flavours*z*C(z))^m for m available internal gaps.
    dressed = [electron]
    for _ in range(2 * depth):
        row = [1]
        for k in range(1, n):
            row.append(dressed[-1][k] + flavours * coefficient(row, electron, k - 1))
        dressed.append(row)
    proper = [0]
    for k in range(1, depth + 1):
        pendant = flavours * coefficient(electron, electron, k - 1)
        smaller = sum(proper[j] * dressed[2*j - 1][k-j] for j in range(1, k))
        proper.append(electron[k] - pendant - smaller)
    return [p * (2*k - 1) * (2*k) for k, p in enumerate(proper)], bhabha[1:]


def series(exe, f, p, depth, column):
    rows = subprocess.check_output([exe, "loops", str(f), str(p), "all", str(depth)], text=True)
    table = [[] for _ in range(depth + 1)]
    for row in csv.DictReader(io.StringIO(rows)):
        entries = table[int(row["loops"])]
        if len(entries) != int(row["closed_loops"]):
            raise ValueError("unexpected loop bucket")
        entries.append(int(row[column]))
    if any(len(entries) != i+1 for i, entries in enumerate(table)):
        raise ValueError("truncated table")
    return table


def square(series, degree, start):
    """Coefficient of a square whose first possible term is at start."""
    pairs = sum(series[i] * series[degree-i] for i in range(start, (degree+1)//2))
    middle = series[degree//2] ** 2 if degree % 2 == 0 else 0
    return 2 * pairs + middle


def check_parity(source, through):
    # Part T of docs/proofs/qed.md. The unsigned check uses differential
    # equations in one variable. Computing all orders costs O(depth^2)
    # integer operations, with no modular arithmetic or interpolation.
    electron = [1]
    y = [0, 1]
    self_energy = [0]
    count = 0
    for row in csv.DictReader(source):
        k = int(row["loops"])
        if k != count or int(row["vertices"]) != 2*k + 2:
            raise ValueError(f"wrong order or size at {count}")
        if k:
            electron.append((2*k - 1) * electron[-1] + square(electron, k-1, 0))
            y.append(k * square(y, k+1, 1))
            smaller = sum(self_energy[i] * y[k+1-i] for i in range(1, k))
            self_energy.append(y[k+1] - smaller)
        # Two labelled insertions, in all gaps or only in internal gaps.
        for column, total, signed in [
            ("connected", (2*k + 1) * (2*k + 2) * electron[k], 2 if k == 0 else 0),
            ("proper", (2*k - 1) * (2*k) * self_energy[k], k * math.comb(2*k, k)),
        ]:
            even = int(row[column + "_even"])
            odd = int(row[column + "_odd"])
            if even + odd != total or even - odd != signed:
                raise ValueError(f"{column} parity check failed at {k}")
        count += 1
    if count != through + 1:
        raise ValueError(f"expected {through+1} parity rows, got {count}")
    print(f"Checked all four parity counts for orders 0..{count-1}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("producer", type=Path)
    parser.add_argument("--depth", type=int, default=12)
    parser.add_argument("--parity-file", type=Path, help="output of qed_counts parity 1 2 all N")
    parser.add_argument("--through", type=int, default=100, help="last parity order N to verify")
    args = parser.parse_args()
    d = args.depth
    if d < 1 or args.through < 0:
        raise ValueError("depth must be positive and last parity order nonnegative")
    tables = [series(args.producer, 1, 2, d, "proper"),
              series(args.producer, 2, 0, d, "connected")]
    # Degree <= L, so d+1 distinct evaluations determine each polynomial.
    for flavours in range(d + 1):
        for table, expected in zip(tables, scalar(flavours, d)):
            for k, row in enumerate(table):
                if sum(c * flavours**i for i, c in enumerate(row)) != expected[k]:
                    raise ValueError((flavours, k, row, expected[k]))
    print(f"Checked both unrestricted loop polynomials through order {d}")
    if args.parity_file:
        with args.parity_file.open() as file:
            check_parity(file, args.through)
    else:
        text = subprocess.check_output(
            [args.producer, "parity", "1", "2", "all", str(args.through)], text=True
        )
        check_parity(io.StringIO(text), args.through)


if __name__ == "__main__":
    main()
