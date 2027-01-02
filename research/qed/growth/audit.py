"""Recompute the loop ratios and their limit without the other modules here.

The only input is ../matching/sequence.csv. The constants use different
series from ratios.py and the limit is taken by rational interpolation.
ratios.csv is read at the end, to compare.
"""
import csv
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
LAST = 50
getcontext().prec = 90


def dec(x):
    return D(x.numerator)/D(x.denominator)


def atan(d):
    return sum(dec(Q((-1)**i, (2*i+1)*d**(2*i+1))) for i in range(200))


PI2 = (4*(2*atan(3)+atan(7)))**2
ZETA3 = D(5)/2*sum(dec(Q((-1)**(k+1), k**3*comb(2*k, k))) for k in range(1, 160))
LOG2 = sum(dec(Q(1, k*2**k)) for k in range(1, 320))
TARGET = {"two": D(1), "three": D(1)/2-1/(8*PI2)}


def bernoulli(last):
    b = [Q(1)]
    for m in range(1, last+1):
        b.append(-sum(comb(m+1, k)*b[k] for k in range(m))/(m+1))
    return b


def table():
    with open(HERE.parent/"matching"/"sequence.csv", newline="") as file:
        rows = {int(r.pop("n")): {k: Q(v) for k, v in r.items()}
                for r in csv.DictReader(file)}
    if list(rows) != list(range(2, LAST+1)):
        raise ArithmeticError("expected every order from 2 to 50")
    return rows


def lower(rows):
    """One and two loops from the published closed forms in Bernoulli numbers."""
    b = bernoulli(2*LAST)
    xi = [None]+[b[2*j]/(2*j) for j in range(1, LAST+1)]
    for n, row in rows.items():
        one = -b[2*n]/(2*n*(2*n-2))
        two = (3*sum(xi[j]*xi[n-j] for j in range(1, n))+(2*n-3)*xi[n-1])/4
        if (one, two) != (row["U0"], row["F"]):
            raise ArithmeticError(f"closed form disagrees at n={n}")


def ratios(rows):
    out = {"two": {}, "three": {}}
    for n, row in rows.items():
        r, z, p, h = (dec(row[k]/row["U0"]) for k in "RZPH")
        out["two"][n] = dec(row["F"]/row["U0"])/PI2
        out["three"][n] = (r+z*ZETA3+PI2*(p+h*LOG2))/PI2**2
    return out


def at_infinity(f, points):
    """Value at infinity of the degree (k,k) rational function through 2k+1 points.

    This is the last reciprocal difference in Thiele's interpolation formula.
    """
    if len(points) % 2 != 1:
        raise ValueError("need an odd number of points")
    old, new = [D(0)]*(len(points)+1), [f[n] for n in points]
    for k in range(1, len(points)):
        old, new = new, [old[i+1]+D(points[i+k]-points[i])/(new[i+1]-new[i])
                         for i in range(len(new)-1)]
    return new[0]


def stored(values):
    """Each ratio must lie in the enclosure found with the other series."""
    with open(HERE/"ratios.csv", newline="") as file:
        rows = {int(row["n"]): row for row in csv.DictReader(file)}
    for name, f in values.items():
        if list(rows) != list(f):
            raise ArithmeticError("the table of enclosures is incomplete")
        for n, row in rows.items():
            if not D(row[name+"_low"]) <= f[n] <= D(row[name+"_high"]):
                raise ArithmeticError(f"{name}-loop enclosure misses n={n}")


def main():
    rows = table()
    lower(rows)
    values = ratios(rows)
    stored(values)
    three = [values["three"][n] for n in rows]
    if three != sorted(three):
        raise ArithmeticError("the three-loop ratio is not increasing")

    print("degree,first,last,step,two-1,three-1/2+1/(8 pi^2)")
    worst = {}
    for k, last, step in ((2,50,1), (4,50,1), (5,50,1), (6,50,1), (8,50,1),
                          (4,42,1), (6,42,1), (6,49,2), (8,50,2)):
        points = range(last-2*k*step, last+1, step)
        error = {name: at_infinity(f, points)-TARGET[name] for name, f in values.items()}
        worst[k, last, step] = error
        print(f"{k},{points[0]},{last},{step}", *(f"{x:.1e}" for x in error.values()), sep=",")
    for key, bound in (((6,50,1), D("1e-14")), ((8,50,1), D("1e-14")),
                       ((6,42,1), D("1e-11")), ((6,49,2), D("1e-11")), ((8,50,2), D("1e-11"))):
        if max(map(abs, worst[key].values())) > bound:
            raise ArithmeticError("the extrapolations disagree")
    # The coefficient of 1/n at two loops is exactly -3/4.
    slope = at_infinity({n: n*(v-1) for n, v in values["two"].items()}, range(34, 51))
    if abs(slope+D(3)/4) > D("1e-12"):
        raise ArithmeticError("the two-loop expansion is not recovered")
    # A shift of the second mass coefficient grows with n and cannot hide.
    shifted = {n: v+(4-4*n)*D("1e-14")/PI2**2 for n, v in values["three"].items()}
    if abs(at_infinity(shifted, range(38, 51))-TARGET["three"]) < D("1e-14"):
        raise ArithmeticError("a wrong mass shift was not noticed")
    print("The second extrapolation agrees.")


if __name__ == "__main__":
    main()
