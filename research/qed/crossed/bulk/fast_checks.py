"""Cross-check the batched calculation against the scalar approach."""

from csv import DictReader
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
from bulk import modes, modes4, validate, evaluate
from checks import verify
from sums import weighted, edge, single, spectrum
from fastsum import Moment, ex, variables
from fast import run


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def fail(call, *args):
    try:
        call(*args)
    except (ValueError, ArithmeticError):
        return
    raise AssertionError(("accepted mutation", call.__name__))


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
                    ref = tuple(row.get((0, j), 0) for j in (0, 2, 3, 4))
                    got = tuple(Q(x, m.scale) for x in m.positive(A, B, L, P))
                    require(got == ref, (A, B, L, P, ref, got))
    # Negative half-integers include regular, single- and double-pole heads.
    for A in (1, 3, 5):
        for B in range(A, 10, 2):
            for L in (-1, -3, -5):
                for k, a, c in ((0, 0, 0), (2, 0, 0), (2, 1, 1), (2, 0, 2)):
                    row = edge(k, a, c, Q(L, 2), Q(A, 2), Q(B, 2), 0)
                    ref = tuple(row.get(key, 0) for key in variables)
                    got = tuple(Q(x, m.scale) for x in m.edge(k, a, c, L, A, B))
                    require(got == ref, (k, a, c, A, B, L, ref, got))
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


def test_rows():
    direct = dict(evaluate(4))
    fast = run(6)
    for i, row in fast.items():
        verify(i, row)
        if i in direct:
            require(row == direct[i], ("direct mismatch", i))
    keys = [(-2, 0), (-1, 0), (0, 0), (0, 2), (0, 3)]
    with Path(__file__).with_name("coefficients.csv").open() as f:
        rows = list(DictReader(f))
    require([int(r["n"]) for r in rows] == list(range(2, 51)), "incomplete table")
    for n, r in enumerate(rows, 2):
        row = dict(
            zip(
                keys,
                map(
                    Q,
                    (r[x] for x in ("double", "simple", "rational", "zeta2", "zeta3")),
                ),
            )
        )
        verify(n, row)
        if n in fast:
            require(row == fast[n], ("stored row mismatch", n))
    for mutation in [{(0, 0): 0}, {(0, 3): 0}, {(0, 1): 1}, {(0, 4): 1}]:
        fail(verify, 2, direct[2] | mutation)


if __name__ == "__main__":
    test_trace()
    test_spectrum()
    test_moments()
    test_rows()
    print("verified trace, spectrum, Mellin recurrences, signed heads and bulk checks")
