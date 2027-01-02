"""Check the crossed and matching tables without importing their producers."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LAST = 50
BASELINE = 8
ORDERS = range(2, LAST+1)


def read(path, columns, last=LAST, bare=False):
    """Consecutive, canonical fractions. Only Xr,R in sequence.csv may be empty."""
    lines = path.read_text(encoding="ascii").splitlines()
    sep = " " if bare else ","
    if not bare and (not lines or lines.pop(0) != "n," + columns):
        raise ValueError(f"{path.name}: wrong column order")
    names = columns.split(",")
    if last is None:
        if not BASELINE-1 <= len(lines) <= LAST-1:
            raise ValueError(f"{path.name}: incomplete or excessive coverage")
    elif len(lines) != last-1:
        raise ValueError(f"{path.name}: expected n=2..{last}")
    rows = {}
    for n, line in enumerate(lines, 2):
        fields = line.split(sep)
        if len(fields) != len(names)+1 or fields[0] != str(n):
            raise ValueError(f"{path.name}: malformed or nonconsecutive row at n={n}")
        row = {}
        for key, text in zip(names, fields[1:], strict=True):
            if path.name == "sequence.csv" and key in ("Xr", "R") and text == "":
                row[key] = None
            else:
                value = Q(text)
                if str(value) != text:
                    raise ValueError(f"{path.name}: noncanonical {key} at n={n}")
                row[key] = value
        rows[n] = row
    return rows


def load(root=ROOT):
    raw = read(root/"crossed"/"coefficients.csv", "G_lead,B_lead,X_zeta3")
    adjacent = read(root/"adjacent"/"bare.txt", "Ad,As,Ar,Az", bare=True)
    exchange = read(root/"exchange"/"bare.txt", "Xd,Xs,Xr,X_zeta3", None, bare=True)
    sequence = read(root/"matching"/"sequence.csv", "U0,F,Xd,Xs,Xr,R0,R,Z,P,H")
    path = root/"matching"/"streamed.csv"
    stream = read(path, "Xd,Xs,Xr", None) if path.exists() else None
    return raw, adjacent, exchange, sequence, stream


def bernoulli(last):
    """B_1=-1/2. Solve (exp(t)-1) sum B_j t^j/j! = t."""
    values = [Q(1)]
    for i in range(1, last+1):
        values.append(-sum(comb(i+1, j)*b for j, b in enumerate(values))/(i+1))
    return values


def lower():
    """One loop, its regulator slope and the finite two-loop self-dual formula."""
    b = bernoulli(2*LAST)
    q = [Q(0)] + [b[2*j]/(2*j) for j in range(1, LAST+1)]
    for n in ORDERS:
        g = 2*q[n]
        u = g/(4-4*n)
        slope = u*sum(Q(1, j) for j in range(1, 2*n-2))
        f = (3*sum(q[j]*q[n-j] for j in range(1, n)) + (2*n-3)*q[n-1])/4
        yield n, g, u, slope, f


def compare(row, wanted, label, n):
    for key, expected in wanted.items():
        if row[key] != expected:
            raise ArithmeticError(f"{label} mismatch in {key} at n={n}")


def verify(banana, raw, adjacent, exchange, sequence, stream):
    """Check all 49 projections and the exact available rational prefix."""
    for rows in (banana, raw, adjacent, sequence):
        if sorted(rows) != list(ORDERS):
            raise ValueError("incomplete projection range")
    last = max(stream) if stream else BASELINE
    if stream is not None and (not BASELINE <= last <= LAST or
                               sorted(stream) != list(range(2, last+1))):
        raise ValueError("invalid streamed range")
    if not exchange or not BASELINE <= max(exchange) <= last or \
            sorted(exchange) != list(range(2, max(exchange)+1)):
        raise ValueError("invalid fixed-dimension range")

    for n, g, u, slope, f in lower():
        p = 4-4*n
        scale = 4**n
        denom = 128*scale
        lead = -8*scale-16*(n+1)*scale*g
        crossed = 8*lead+7*banana[n]
        compare(raw[n], {"G_lead": lead, "B_lead": banana[n], "X_zeta3": crossed},
                "crossed", n)
        compare(adjacent[n], {"Az": 32*scale, "Ad": scale*(18*p-12)*g,
                              "As": scale*((48*p-32)*f+(48*p-151)*g+24*u
                                           +(18*p-12)*p*slope)}, "adjacent", n)
        row = sequence[n]
        xd = scale*24*g
        xs = scale*(64*f+20*g-48*u+24*p*slope)
        compare(row, {"U0": u, "F": f, "Xd": xd, "Xs": xs,
                      "Z": (crossed+2*adjacent[n]["Az"])/denom-3*g/4,
                      "P": -5*g/16, "H": g/2}, "matching", n)
        if (row["Xr"] is not None, row["R"] is not None) != (n <= last, n <= last):
            raise ValueError(f"mismatched rational coverage at n={n}")
        if n <= last:
            compare(row, {"R": row["R0"]+row["Xr"]/denom}, "assembly", n)
            wanted = {"Xd": xd, "Xs": xs, "Xr": row["Xr"]}
            if stream is not None:
                compare(stream[n], wanted, "streamed", n)
            if n in exchange:
                compare(exchange[n], {**wanted, "X_zeta3": crossed}, "exchange", n)
    return last
