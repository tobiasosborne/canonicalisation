"""Cross-check the batched calculation against the scalar approach.

The optional argument is the last order replayed by both calculations.
"""

from fractions import Fraction as Q
from math import comb, factorial
from random import Random
import sys

import bulk
from arc import form
from bulk import modes, modes4, validate, evaluate
from checks import verify
from sums import weighted, edge, single, spectrum
from fastsum import Moment, channels, ex, variables
from fast import regulator, run
from table import KEYS, read


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def fail(call, *args):
    try:
        call(*args)
    except (ValueError, ArithmeticError):
        return
    raise AssertionError(("accepted mutation", call.__name__))


def compare_edge(m, row, k, a, c, L, A, B):
    require(not set(row) - set(variables), ("dropped channel", row))
    ref = tuple(row.get(key, 0) for key in variables)
    got = tuple(Q(x, m.scale) for x in m.edge(k, a, c, L, A, B))
    require(got == ref, (k, a, c, A, B, L, ref, got))


def test_deep_moments():
    """Seeded indices well away from the seeds of the recurrences."""
    m, rng = Moment(20), Random(50)
    # The odd radial terms that occur, with their largest phase |nu|.
    inventory = {(1, 0, 0): 1, (2, 0, 0): 2, (2, 0, 1): 1, (2, 1, 1): 1}
    seen = {(q[:3], q[3]) for q in modes4() if q[4]}
    require(
        seen == {(s, p) for s, v in inventory.items() for p in range(1, v + 1)},
        "odd modes",
    )
    for _ in range(80):
        odd = rng.randrange(2)
        if odd:
            k, a, c = rng.choice(list(inventory))
        else:
            k = rng.randrange(3)
            a = rng.randrange(k + 1)
            c = rng.randrange(a, k + 1)
        A = 2 * rng.randrange(1, 16) - 1 + odd
        B = 2 * rng.randrange(1, 16) - 1 + odd
        A, B = min(A, B), max(A, B)
        if odd:
            L = 2 * rng.randrange(1, inventory[k, a, c] + 1)
        else:
            L = 2 * rng.randrange(-15, 16) + 1
        row = edge(k, a, c, Q(L, 2), Q(A, 2), Q(B, 2), odd)
        compare_edge(m, row, k, a, c, L, A, B)


def test_negative_powers():
    """The finite exponential sum equals the analytically continued moment."""
    for a2 in (-3, -2, -1):
        a = Q(a2, 2)
        for b in (1 - a, 2 - a, 5 - a):
            for odd in (0, 1):
                poly, poles = form(a, b, odd)
                require(not poly, "trigamma in an elementary moment")
                for i in range(1, 4):
                    L = i - a
                    got = sum(v / (L - s) for (_, s, _), v in poles.items())
                    ref = single(a, b, odd, L)
                    require(ref == ({(0, 0): got} if got else {}), (a, b, odd, L))


def test_regulator():
    """Substitute T^2=z/(1+z), X^2=1-4P in the direct logarithm."""
    n = 9
    den, log, _ = regulator(n)
    direct = bulk.regulator(n)[1]
    for square in (Q(0), Q(1, 9), Q(4, 25), Q(3, 4)):
        P = (1 - square) / 4
        values = [sum(v * square**i for i, v in row.items()) for row in direct]
        for j in range(n + 1):
            # [z^j] of (z/(1+z))^i
            ref = sum(
                values[i] * (-1) ** (j - i) * comb(j - 1, j - i)
                for i in range(1, j + 1)
            )
            got = sum(v * P**i for i, v in enumerate(log[j]))
            require(Q(got, den) == ref, ("regulator", square, j))


def test_moments():
    m = Moment(10)
    for A in range(1, 10):
        for B in range(A, 10, 2):
            for L in range(2 - A % 2, 8, 2):
                for P in [None, L - 2, L - 4] + ([0] if A % 2 else []):
                    row = weighted(
                        Q(A, 2),
                        Q(B, 2),
                        1 - A % 2,
                        Q(L, 2),
                        None if P is None else Q(P, 2),
                    )
                    got = [Q(x, m.scale) for x in m.positive(A, B, L, P)]
                    ref = dict(zip([(0, j) for j in (0, 2, 3, 4)], got))
                    # A zero cutoff channel and an absent one are the same row.
                    got, ref = row, {i: v for i, v in ref.items() if v}
                    require(got == ref, (A, B, L, P, ref, got))
    # Negative half-integers include regular, single- and double-pole heads.
    for A in (1, 3, 5):
        for B in range(A, 10, 2):
            for L in (-1, -3, -5):
                for k, a, c in ((0, 0, 0), (2, 0, 0), (2, 1, 1), (2, 0, 2)):
                    row = edge(k, a, c, Q(L, 2), Q(A, 2), Q(B, 2), 0)
                    compare_edge(m, row, k, a, c, L, A, B)
    require(single(Q(1, 2), Q(1, 2), 0, Q(1, 2)) == {(0, 2): 1}, "trigamma seed")
    require(
        single(Q(-3, 2), Q(3, 2), 0, Q(3, 2))[-2, 0] == Q(1, 2),
        "exceptional double pole",
    )


def test_spectrum():
    for k in range(3):
        for a in range(k + 1):
            for c in range(a, k + 1):
                for L in (Q(-3, 2), Q(1, 2), Q(5, 2)):
                    poles = spectrum(k, a, c, L)
                    for i in range(5):
                        ref = Q(
                            factorial(a)
                            * factorial(c)
                            * factorial(k + i - a)
                            * factorial(k + i - c),
                            factorial(k + 1) * factorial(k + i + 1) * factorial(i),
                        ) / (2 * (i + L))
                        got = sum(
                            w if p is None else w / (L + i - p)
                            for p, w in poles.items()
                        )
                        require(got == ref, (k, a, c, L, i, ref, got))


def test_trace():
    trace = modes()
    validate(trace)
    require((len(trace), len(modes4())) == (232, 118), "unexpected mode count")
    q = next(q for q in trace if q[-1])
    fail(validate, trace | {q: trace[q] + 1})
    key = (2, 0, 0, 0, 0, 0, 0)
    fail(validate, trace | {key: trace.get(key, 0) + 1})
    fail(ex, 5, 2)
    for n in (1, True, 2.0):
        fail(run, n)


def test_rows(limit):
    """Both expansions and the saved table agree in every channel."""
    direct = dict(evaluate(limit))
    fast = run(limit)
    rows = read()
    require(list(direct) == list(fast) == list(range(2, limit + 1)), "missing order")
    for i, row in fast.items():
        verify(i, row)
        require(row == direct[i], ("direct mismatch", i))
        require(row == rows[i], ("stored row mismatch", i))
        require(set(row) == set(KEYS), ("channel inventory", i))
    for mutation in [{(0, 0): 0}, {(0, 3): 0}, {(0, 1): 1}, {(0, 4): 1}, {(-1, 4): 1}]:
        fail(verify, 2, direct[2] | mutation)


def test_channels():
    row = {(0, 0): Q(1), (0, 4): Q(2)}
    require(channels(row, (0, 2), Q(2)) == (1, 0), "channels")
    for extra, tail in (({}, 0), ({(0, 1): Q(1)}, 2), ({(-1, 0): Q(1)}, 2)):
        fail(channels, row | extra, (0, 2), tail)


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    test_trace()
    test_spectrum()
    test_channels()
    test_moments()
    test_deep_moments()
    test_negative_powers()
    test_regulator()
    test_rows(limit)
    print(f"verified moments, regulator and two expansions through {2 * limit} photons")
