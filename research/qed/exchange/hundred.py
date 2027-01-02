"""Small arithmetic replay for the archived 100-photon calculation."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
from pathlib import Path
import sys

import generate
from simplex import ref, lower_difference

HERE = Path(__file__).resolve().parent
ORDER = 50


def line(*fields):
    return " ".join(map(str, fields))+"\n"


def sum_parts(parts, zeta):
    """Check all four raw records and restore the signed sunset term."""
    rows = parts.splitlines(keepends=True)
    if len(rows) != 4:
        raise ArithmeticError("expect three ranks and one correction")
    result = [Q(0)]*3
    for k,row in enumerate(rows[:3]):
        values = tuple(map(Q,row.split()[3:]))
        if len(values) != 4 or row != line(ORDER,k,-1,*values) or values[0]:
            raise ArithmeticError(f"invalid rank {k}")
        for i,v in enumerate(values[1:]):
            result[i] += v
    delta = Q(rows[3])
    if rows[3] != line(delta):
        raise ArithmeticError("invalid correction")
    result[2] += delta
    return (*result, zeta)


def check_poles(rows):
    """Predict the X poles with no X data in the right hand side."""
    adj = {}
    for text in (HERE.parent/"adjacent/bare.txt").read_text().splitlines():
        n, double, simple, _, _ = text.split()
        adj[int(n)] = (Q(double),Q(simple))
    lower = ref.sunset_table(max(rows))
    for n,values in rows.items():
        (u0,u1,_),(v,w,_),_ = lower[n]
        p = 4-4*n
        b = Q(9,32)*p*p
        a = p*Q(45,64)-Q(18,32)+Q(3,4)*p*(p-1)-Q(9,16)*(2*p-1)
        double = -128*4**n*(-Q(3,4)*p*v+b*u0)-2*adj[n][0]
        simple = -128*4**n*(-Q(3,4)*p*w+(3-p)*v+a*u0+b*u1)-2*adj[n][1]
        if values[:2] != (double,simple):
            raise ArithmeticError(f"mass-insertion pole check at n={n}")


def check(parts):
    row = sum_parts(parts,generate.periods()[ORDER])
    if line(ORDER,*row) != (HERE/"hundred.txt").read_text():
        raise ArithmeticError("changed 100-photon result")
    return row


def replay(binary):
    """Compute each rank anew without access to the cut table."""
    n = ORDER
    edges = ref.edge_rows(2*n)
    with ThreadPoolExecutor(3) as pool:  # each rank is a process of its own
        ranks = list(pool.map(lambda k: generate.rank(binary,n,k,edges,mode="both"),range(3)))
    correction = lower_difference(n,edges,ref.sunset_table(n))
    parts = "".join(line(n,k,-1,*v[:4]) for k,v in enumerate(ranks))+line(correction)
    if parts != (HERE/"hundred.parts").read_text():
        raise ArithmeticError("rational projection or correction mismatch")
    z = [sum(v[i] for v in ranks) for i in range(4,8)]
    if any(z[:-1]):
        raise ArithmeticError("pole in the zeta projection")
    row = sum_parts(parts,z[-1])
    if line(n,*row) != (HERE/"hundred.txt").read_text():
        raise ArithmeticError("full row mismatch")
    check_poles({n:row})
    print(n,*row)


if __name__ == "__main__":
    replay(Path(sys.argv[1]).resolve())
