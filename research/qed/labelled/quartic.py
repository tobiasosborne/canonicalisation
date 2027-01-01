"""Combine independently labelled bare inputs at the pole mass.

U,V are supplied as rational functions of d. For W we use the three
meromorphic vacuum masters in the shared normalization. The mass
counterterms are evaluated in Q(d) before extracting Laurent coefficients.
"""

import json
from fractions import Fraction as Q
from pathlib import Path
import sys

INPUT = Path(__file__).resolve().parent / "inputs"
sys.path.insert(0, str(INPUT.parents[1] / "masters"))
from rational import d, Rat
from evaluate import distinct, laurent, series


def read(name):
    return json.loads((INPUT/name).read_text(), object_pairs_hook=distinct)


def rat(row):
    x = Rat(row["num"], row["den"])
    if x.json() != row:
        raise ValueError("noncanonical fraction")
    return x


def bare(claim, divisor):
    """The directed sum already contains every rooted occurrence."""
    if set(claim) != {"AABB","ABAB"}:
        raise ValueError("missing channel")
    total = {}
    for graph in claim.values():
        values = laurent([rat(graph["masters"][m]) for m in "TMN"])
        saved = {str(i):{k:str(x) for k,x in row.items()} for i,row in values.items()}
        if saved != graph["overGammaCubed"] or graph["through"] != 0:
            raise ArithmeticError("incorrect Laurent expansion")
        for power,row in values.items():
            for name,x in row.items():
                key = (power,name)
                total[key] = total.get(key,0)+x/divisor
    return total


def finite(terms, ct):
    answer = terms.copy()
    for i,x in series(ct,0).items():
        answer[i,"1"] = answer.get((i,"1"),0)+x
    if any(i and x for (i,key),x in answer.items()):
        raise ArithmeticError(f"uncancelled pole in {answer}")
    return {key:x for (i,key),x in answer.items() if not i and x}


def match(lower,claim,divisor):
    U,V = rat(lower["U"]),rat(lower["V"])
    eps = (4-d)/2
    p,q = -4-2*eps,-4-4*eps
    u = -3/(4*eps)-1/(1-2*eps)
    v = 9/(32*eps*eps)+45/(64*eps)+Rat(199)/128
    one = finite({},U)
    two = finite({},V+p*u*U)
    ct = q*u*V+(p*v+p*(p-1)*u*u/2)*U
    three = finite(bare(claim,divisor),ct)
    # Remaining finite terms of the two-loop mass shift.
    for key,c in (("pi^2",Q(-5,16)),("zeta3",Q(-3,4)),("pi^2*L",Q(1,2))):
        three[key] = three.get(key,0)-4*one["1"]*c
    return one,two,three


def combine(plus,mixed):
    """Recover the two invariant couplings, in units e^4/(pi^2 m^4)."""
    return tuple({k:(s*plus.get(k,0)-mixed.get(k,0))/16
                  for k in sorted(plus.keys() | mixed.keys())} for s in (-1,1))


def run(lower,plus_claim,mixed_claim):
    plus = match(lower["plus"],plus_claim,2048)
    mixed = match(lower["mixed"],mixed_claim,1024)
    coeffs = [combine(x,y) for x,y in zip(plus,mixed,strict=True)]
    if (coeffs[0] != ({"1":Q(1,1440)},{"1":Q(7,5760)})
            or coeffs[1] != ({"1":Q(40,9*1440)},{"1":Q(7*1315,5760*252)})):
        raise ArithmeticError("incorrect one- or two-loop invariant")
    if mixed[2] != {"1":Q(-461917,221184),"zeta3":Q(703559,442368),
                    "pi^2":Q(-11,576),"pi^2*L":Q(11,360)}:
        raise ArithmeticError("incorrect mixed finite coefficient")
    if coeffs[2] != ({"1":Q(286213,2211840),"zeta3":Q(-452303,4423680),
                      "pi^2":Q(1,1152),"pi^2*L":Q(-1,720)},
                     {"1":Q(1164733,8847360),"zeta3":Q(-1708583,17694720),
                      "pi^2":Q(7,4608),"pi^2*L":Q(-7,2880)}):
        raise ArithmeticError("incorrect three-loop invariant")
    for label,row in zip(("plus","mixed","A","B"),(plus[2],mixed[2],*coeffs[2])):
        print(label," ".join(f"{key}={row[key]}" for key in sorted(row)))
    return coeffs


if __name__ == "__main__":
    run(read("lower.json"),read("z2.first.json"),read("mixed.first.json"))
