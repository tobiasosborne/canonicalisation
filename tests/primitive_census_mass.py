"""Exact sums of symmetry factors, computed without generating any graph.

In zero dimensions the path integral of a scalar with interaction g x^4/4! is
a power series. It adds 1/|Aut| over all quartic graphs. Its skeleton
expansion isolates the completed primitive graphs. Only rational arithmetic
from the standard library is used. See docs/proofs/primitive-census.md.

With the path of the primitive_census example, also run it and compare.
"""

import argparse
from fractions import Fraction
from math import factorial
import subprocess


def multiply(a, b):
    size = len(a)
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(size)]


def inverse(a):
    b = [1 / a[0]]
    for k in range(1, len(a)):
        b.append(-b[0] * sum(a[i] * b[k - i] for i in range(1, k + 1)))
    return b


def moment(k, size):
    """Sum over n quartic vertices and k labelled ends, for even k."""

    def pairings(ends):
        return Fraction(factorial(ends), 2 ** (ends // 2) * factorial(ends // 2))

    return [pairings(4 * n + k) / (24**n * factorial(n)) for n in range(size)]


def skeleton(size):
    """Coefficients of the primitive four-point graphs in the dressed vertex."""
    vacuum = inverse(moment(0, size))
    line = multiply(moment(2, size), vacuum)
    four = multiply(moment(4, size), vacuum)
    square = multiply(line, line)
    # The connected four-point function with its legs and lines absorbed.
    connected = [a - 3 * b for a, b in zip(four, square)]
    dressed = multiply(connected, inverse(square))
    assert dressed[:2] == [0, 1]
    # Subtract the bare vertex and the chains of bubbles in three channels.
    # What remains is a series in the dressed vertex.
    bare = [Fraction(0)] + square[:-1]
    half = [Fraction(1)] + [x / 2 for x in dressed[1:]]
    chains = multiply(multiply(dressed, dressed), inverse(half))
    rest = [d - b - Fraction(3, 2) * c for d, b, c in zip(dressed, bare, chains)]
    result = [Fraction(0)] * size
    power = [Fraction(1)] + [Fraction(0)] * (size - 1)
    for k in range(size):
        result[k] = rest[k]
        rest = [r - result[k] * p for r, p in zip(rest, power)]
        power = multiply(power, dressed)
    return result


def labelled(last):
    """Completed primitive graphs on labelled vertices, indexed by their number."""
    counts = {3: 1}
    for legs, weight in enumerate(skeleton(last)):
        n = legs + 1
        if n >= 4:
            count = weight * factorial(n) / (24 * n)
            assert count.denominator == 1 and count >= 0, n
            counts[n] = count.numerator
    return counts


# Table 3 of Balduf, JHEP 11 (2023) 160, gives 24 (L + 2) sum 1/|Aut|.
PUBLISHED = {
    5: "31/2",
    6: "529/6",
    7: "2277/4",
    8: "16281/4",
    9: "254633/8",
    10: "2157349/8",
    11: "39327755/16",
    12: "383531565/16",
    13: "7968073183/32",
    14: "87837901499/32",
    15: "6145866829559/192",
    16: "75602802752227/192",
    17: "1957218888255863/384",
    18: "26597510458983139/384",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("binary", nargs="?", help="primitive_census example")
    parser.add_argument("--through", type=int, default=13, help="vertices to enumerate")
    parser.add_argument("--table", type=int, default=20, help="vertices to tabulate")
    args = parser.parse_args()
    counts = labelled(max(args.through, args.table, 20))
    for loops, value in PUBLISHED.items():
        n = loops + 2
        assert Fraction(24 * n * counts[n], factorial(n)) == Fraction(value), n
    for n in range(3, args.table + 1):
        print(n, counts[n])
    if args.binary:
        for n in range(3, args.through + 1):
            run = [args.binary, "count", str(n)]
            text = subprocess.run(run, check=True, capture_output=True, text=True).stdout
            fields = dict(line.split(" ", 1) for line in text.splitlines()[1:])
            assert int(fields["labelled"]) == counts[n], n
        print(f"enumeration agrees through {args.through} vertices")


if __name__ == "__main__":
    main()
