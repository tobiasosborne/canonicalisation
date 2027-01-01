"""Compare the four-dimensional crossed integral with the dimensional stream.

    python3 -B research/qed/crossed/bulk/compare.py          summary
    python3 -B research/qed/crossed/bulk/compare.py --rows   predicted X_r

The left side is coefficients.csv plus the local conversion of
subtraction/arcs.py. It never sees the stream. The right side is whatever
stream rows the repository stores. Each test is an exact rational equality.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

from table import LIMIT, read

HERE = Path(__file__).resolve().parent
QED = HERE.parents[1]
for folder in ("subtraction", "matching"):
    sys.path.insert(0, str(QED / folder))
from arcs import projection
from match import COMPLETE_TO, PROJECTED_TO, read_rows
from subtraction import lower, regulator

for folder in ("subtraction", "matching"):
    sys.path.remove(str(QED / folder))

ORDERS = range(2, LIMIT + 1)
# Written at 2027-01-01T23:26:42Z from coefficients.csv of ed1653a. The
# stream had no row at these orders then. See README.md.
FROZEN = "bbe35fb94f880079764a8f749b3687cb403e1aa2a0eeb76460f2db367322d474"
BLIND = range(41, 50)


def conversions():
    """Both poles in each regulator, and the two finite shifts.

    Everything here comes from one- and two-loop data. The double poles
    coincide. The simple poles belong to different regulators.
    """
    data = lower(LIMIT)
    out = {}
    for n in ORDERS:
        arc = projection(n, *data[n][:2])
        double, simple, _ = regulator(n, *data[n][:2])
        if double != arc[0]:
            raise ArithmeticError(("regulator double pole", n))
        out[n] = (*arc, simple)
    return out


def periods():
    """The zeta(3) multipliers from the two cut projections."""
    rows = read_rows(
        HERE.parent / "coefficients.csv", PROJECTED_TO, "n,G_lead,B_lead,X_zeta3"
    )
    return {n: row[2] for n, row in rows.items()}


def streams():
    """Every stored row as (source, double, simple, X_r, zeta(3) or None)."""
    stored = read_rows(QED / "matching/streamed.csv", COMPLETE_TO, "n,Xd,Xs,Xr")
    rows = [(n, "streamed.csv", *row, None) for n, row in stored.items()]
    n, *row = (QED / "exchange/hundred.txt").read_text().split()
    if len(row) != 4:
        raise ArithmeticError("malformed hundred-photon row")
    return rows + [(int(n), "hundred.txt", *map(Q, row))]


def frozen(source=None):
    """Read the frozen prediction. Any changed byte is an error."""
    source = (HERE / "frozen.txt").read_bytes() if source is None else source
    if sha256(source).hexdigest() != FROZEN:
        raise ArithmeticError("changed frozen prediction")
    rows = dict(line.split() for line in source.decode("ascii").splitlines())
    return {int(n): Q(x) for n, x in rows.items()}


def predict(bulk, shifts, zeta):
    """Convert each bulk row to (double, simple, X_r, zeta(3)) in d=4-2e.

    Refuse a wrong arc pole or an uncancelled period.
    """
    if not list(bulk) == list(shifts) == list(zeta) == list(ORDERS):
        raise ArithmeticError("missing or misplaced order")
    out = {}
    for n in ORDERS:
        row = bulk[n]
        double, arc, rational, zeta2, simple = shifts[n]
        if (row[-2, 0], row[-1, 0]) != (double, arc):
            raise ArithmeticError(("local pole", n))
        if row[0, 2] + zeta2:
            raise ArithmeticError(("uncancelled zeta(2)", n))
        if row[0, 3] != zeta[n]:
            raise ArithmeticError(("cut projection", n))
        out[n] = (double, simple, row[0, 0] + rational, zeta[n])
    return out


def compare(prediction, stream):
    """Require equality at every stored order and return those orders."""
    if not stream:
        raise ArithmeticError("no stream to compare")
    for n, source, *row in stream:
        if n not in prediction:
            raise ArithmeticError(("order without prediction", n))
        names = ("double", "simple", "X_r", "zeta(3)")
        for name, x, y in zip(names, prediction[n], row):
            if y is not None and x != y:
                raise ArithmeticError((name, source, n))
    return sorted({n for n, *_ in stream})


def spans(orders):
    """Print sorted orders as ranges."""
    out = []
    for n in orders:
        if out and out[-1][1] == n - 1:
            out[-1][1] = n
        else:
            out.append([n, n])
    return ", ".join(str(a) if a == b else f"{a}-{b}" for a, b in out) or "none"


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--rows", action="store_true", help="print n and X_r")
    args = parser.parse_args()
    prediction = predict(read(), conversions(), periods())
    finite = {n: row[2] for n, row in prediction.items()}
    if finite != frozen():
        raise ArithmeticError("table differs from the frozen prediction")
    seen = compare(prediction, streams())
    if args.rows:
        for n, x in finite.items():
            print(n, x)
        return
    print("arc poles, zeta(2) cancellation and zeta(3) agree at n =", spans(ORDERS))
    print("X_r and both dimensional poles equal the stream at n =", spans(seen))
    print("  of which predicted blind:", spans([n for n in seen if n in BLIND]))
    rest = [n for n in ORDERS if n not in seen]
    print("X_r predicted, no stored stream row:", spans(rest))


if __name__ == "__main__":
    main()
