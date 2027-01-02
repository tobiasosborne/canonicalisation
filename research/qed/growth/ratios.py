"""Exact enclosures for the finite-order two- and three-loop ratios."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"matching"))
from match import coefficients

PLACES = 24
UNIT = 10**PLACES
DEPTH = 8


def atan(d, m):
    s = sum(Q((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(m))
    t = s+Q((-1)**m, (2*m+1)*d**(2*m+1))
    return min(s,t), max(s,t)


def zeta(m):
    # Cube integrals of (1-xyz)^i from successive integrations.
    a = b = total = Q()
    for j in range(1, m+1):
        a += Q(1, j)
        b += a/j
        total += b/(j*2**j)
    return 4*total/3, 4*(total+Q(1, 2**m))/3


def narrow(lo, hi, places):
    unit = 10**places
    return Q(lo*unit//1, unit), Q(-(-hi*unit//1), unit)


def constants():
    a, b = atan(5, 40)
    c, d = atan(239, 14)
    pi0, pi1 = 16*a-4*d, 16*b-4*c
    log = sum(Q(2, (2*i+1)*3**(2*i+1)) for i in range(64))
    log1 = log+Q(9, 4*129*3**129)
    return (*narrow(pi0*pi0, pi1*pi1, 40),
            *narrow(*zeta(180), 40), *narrow(log, log1, 40))


def scaled(row):
    d = row.finite()
    return tuple(d[key]/row.one for key in ("1", "zeta3", "pi^2", "pi^2*L"))


def ratios(row, bounds):
    a, b, s, t, l, u = bounds
    r, z, p, h = scaled(row)
    f = row.two/row.one
    if not (0 < a <= b and 0 < s <= t and 0 < l <= u
            and min(f,z,p) >= 0 and h <= 0):
        raise ArithmeticError("the sign assumptions of the enclosure failed")
    low = r + z*s + p*a + h*b*u
    high = r + z*t + p*b + h*a*l
    if low <= 0:
        raise ArithmeticError("positive ratio required")
    result = (*narrow(f/b, f/a, PLACES),
              *narrow(low/(b*b), high/(a*a), PLACES))
    for lo, hi in (result[:2], result[2:]):
        if not (0 <= lo <= hi and hi-lo <= Q(2, UNIT)):
            raise ArithmeticError("insufficient precision or invalid enclosure")
    return result


def weights(n, k):
    """Finite differences of x^k f(x)/k!. They remove 1/x,...,1/x^k at n-k..n."""
    return {n-k+i: Q((-1)**(k-i)*(n-k+i)**k, factorial(i)*factorial(k-i))
            for i in range(k+1)}


def combine(table, column, n, k):
    """Enclose the weighted sum of one ratio. Each sign picks its endpoint."""
    low = high = Q()
    for m, w in weights(n, k).items():
        a, b = table[m][column:column+2]
        low += w*(a if w > 0 else b)
        high += w*(b if w > 0 else a)
    return low, high


def digits(value):
    raw = value*UNIT
    if raw < 0 or raw.denominator != 1:
        raise ValueError("not a nonnegative decimal endpoint")
    a,b = divmod(int(raw), UNIT)
    return f"{a}.{b:0{PLACES}d}"


def csv_rows(rows, bounds):
    yield "n,two_low,two_high,three_low,three_high"
    for row in rows:
        yield ",".join([str(row.n), *map(digits,ratios(row, bounds))])


def limits(table, bounds):
    """Distances from 1 and from 1/2-1/(8 pi^2) after removing k powers."""
    a, b = bounds[:2]
    n = max(table)
    for k in range(DEPTH+1):
        two, three = combine(table, 0, n, k), combine(table, 2, n, k)
        yield k, two[0]-1, two[1]-1, three[0]-Q(1, 2)+1/(8*b), three[1]-Q(1, 2)+1/(8*a)


def lean_limits(table, bounds):
    """Closed statements about the last DEPTH+1 rows."""
    n = max(table)
    w = weights(n, DEPTH)
    data = ",".join(f"({m},{x},{','.join(map(str, table[m]))})" for m, x in w.items())
    *_, (_, a, b, c, d) = limits(table, bounds)
    a, b, c, d = (v for x in ((a, b), (c, d)) for v in narrow(*x, 12))
    yield f"""def tail : List (Rat × Rat × Rat × Rat × Rat × Rat) := [{data}]
def low (w a b : Rat) : Rat := if 0 ≤ w then w*a else w*b
theorem tail_weights : (List.range {DEPTH+1}).all (fun j =>
    (tail.map fun (m,w,_) => w/m^j).sum = if j = 0 then 1 else 0) = true := by decide +kernel
theorem tail_two : 1+({a}) ≤ (tail.map fun (_,w,a,b,_,_) => low w a b).sum ∧
    (tail.map fun (_,w,a,b,_,_) => low w b a).sum ≤ 1+({b}) := by decide +kernel
theorem tail_three :
    1/2-1/(8*pb)+({c}) ≤ (tail.map fun (_,w,_,_,a,b) => low w a b).sum ∧
    (tail.map fun (_,w,_,_,a,b) => low w b a).sum ≤ 1/2-1/(8*pa)+({d}) ∧
    1/2-1/(8*pa)+({d}) < 1/2-1/80 := by decide +kernel"""


def lean(rows, bounds):
    a,b,s,t,l,u = bounds
    yield f"""import Bounds
open QED.Growth
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def pa : Rat := {a}
def pb : Rat := {b}
def za : Rat := {s}
def zb : Rat := {t}
def la : Rat := {l}
def lb : Rat := {u}

theorem pi_sums : 0 < piLow ∧ 0 < pa ∧ pa ≤ piLow*piLow ∧
    piHigh*piHigh ≤ pb := by decide +kernel
theorem log_sums : 0 < la ∧ la ≤ logLow ∧ logHigh ≤ lb := by decide +kernel
theorem zeta_sums : za ≤ zLow ∧ zHigh ≤ zb := by decide +kernel
"""
    for row in rows:
        r,z,p,h = scaled(row)
        fi = row.finite()
        f = row.two/row.one
        aa,ab,ba,bb = ratios(row, bounds)
        yield f"""theorem row_{row.n} :
    let fr : Rat := {f}
    let r : Rat := {r}
    let z : Rat := {z}
    let p : Rat := {p}
    let h : Rat := {h}
    let v : Rat := {row.one}
    let a : Rat := {aa}
    let b : Rat := {ab}
    let c : Rat := {ba}
    let d : Rat := {bb}
    v ≠ 0 ∧ fr*v = ({row.two}) ∧ r*v = ({fi['1']}) ∧ z*v = ({row.zeta}) ∧
    p*v = ({row.pi2}) ∧ h*v = ({row.pi2_log2}) ∧
    0 ≤ a ∧ a ≤ b ∧ b-a ≤ 2/{UNIT} ∧ a*pb ≤ fr ∧ fr ≤ b*pa ∧
    0 ≤ z ∧ 0 ≤ p ∧ h ≤ 0 ∧ 0 ≤ c ∧ c ≤ d ∧ d-c ≤ 2/{UNIT} ∧
    c*(pb*pb) ≤ r+z*za+p*pa+h*(pb*lb) ∧ r+z*zb+p*pb+h*(pa*la) ≤ d*(pa*pa)
    := by decide +kernel"""
    yield from lean_limits({row.n: ratios(row, bounds) for row in rows}, bounds)


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true")
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--limits", action="store_true",
                      help="remove powers of 1/n from the last rows")
    args = parser.parse_args()
    bounds = constants()
    rows = list(coefficients().values())
    if args.lean:
        print(*lean(rows, bounds), sep="\n")
    elif args.limits:
        print("k,two-1,three-1/2+1/(8 pi^2)")
        for k, a, b, c, d in limits({r.n: ratios(r, bounds) for r in rows}, bounds):
            print(f"{k},{float((a+b)/2):.2e},{float((c+d)/2):.2e}")
    else:
        text = "\n".join(csv_rows(rows, bounds))+"\n"
        if args.check:
            if (HERE/"ratios.csv").read_bytes() != text.encode("ascii"):
                raise SystemExit("ratio table differs")
            print(f"Checked {len(rows)} pairs of enclosures at {PLACES} decimal places.")
        else:
            print(text, end="")


if __name__ == "__main__":
    main()
