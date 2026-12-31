"""One closed electron loop, local 1PI, on shell, z=e² F₊·F₊/m⁴.

Emit A_n=π² c_n^(1), B_n=(π²/a)c_n^(2), a=α/π, as reduced fractions.
"""

import argparse
from fractions import Fraction as Q
from math import comb


def coefficients(last):
    """Yield (n,A_n,B_n) from the Bernoulli and digamma expansions."""
    if last < 2:
        raise ValueError("the vacuum and Maxwell terms are subtracted")
    b = [Q(1)]
    q = [Q(0)]
    for n in range(1, last + 1):
        # [t^(2n+1)] (e^t - 1) sum B_j t^j/j! = 0, B_1 = -1/2.
        odd = 2 * n + 1
        b.append((Q(odd, 2) - sum(comb(odd, 2*k) * b[k] for k in range(n))) / odd)
        q.append(b[n] / (2*n))
        if n >= 2:
            square = sum(q[k] * q[n-k] for k in range(1, n))
            yield n, q[n] / (8 * (2*n-2)), -((2*n-3)*q[n-1] + 3*square) / 32


def csv_rows(last):
    yield "n,A_n,B_n\n"
    for n, a, b in coefficients(last):
        yield f"{n},{a},{b}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int, nargs="?", default=50, help="N/2, inclusive")
    args = parser.parse_args()
    if args.last < 2:
        parser.error("last must be at least 2")
    for line in csv_rows(args.last):
        print(line, end="")
