"""Exact on-shell matching of the one-electron-loop 1PI weak-field series.

Use epsilon triples after clearing a pole of order L-1 at L loops.
Keep 1, pi², zeta(3), pi² log(2) as formal symbols in the finite part.
"""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'twoloop'))
sys.path.insert(0, str(ROOT / 'series'))
from diagonal import batch
from predictions import BLIND

# These degrees must have BOTH calculations. A missing file is a failed
# check, never an implicit downgrade to one method.
MOMENTUM = (2, 3, 4)

# u = ε z_1 / R, v = ε² z_2 / R². See OnShell.lean.
U = (Q(-3, 4), Q(-1), Q(-2))
V = (Q(9, 32), Q(45, 64), Q(199, 128))
V_PERIODS = {'pi^2': Q(-5, 16), 'zeta3': Q(-3, 4), 'pi^2*L': Q(1, 2)}


def mul(*args):
    a, b, c = Q(1), Q(0), Q(0)
    for x, y, z in args:
        a, b, c = a*x, a*y+b*x, a*z+b*y+c*x
    return a, b, c


def sum_terms(*rows):
    """Sum sparse maps from (epsilon exponent, monomial) to exact coefficient."""
    out = {}
    for row in rows:
        for key, x in row.items():
            value = out.get(key, 0) + x
            if value:
                out[key] = value
            else:
                out.pop(key, None)
    return out


def correction(n, one, two):
    """Inputs U[0..2], V[-1..1]. Return the additive three-loop subtraction."""
    if type(n) is not int or n < 2:
        raise ValueError("the weak-field series starts at n=2")
    p = 4-4*n
    d1, d2 = (p,-2,0), (p,-4,0)
    first = mul(d2, U, two)
    mass = mul(d1, V, one)
    repeat = mul(d1, (p-1,-2,0), U, U, one)
    return sum_terms(
        {(i-2, '1'): x+y+z/2 for i, (x,y,z) in enumerate(zip(first,mass,repeat))},
        {(0, label): p*one[0]*val for label, val in V_PERIODS.items()})


def project(n, raw):
    """Combine the two bare b^(2n) inputs. Keep each pole order separate."""
    if type(n) is not int or n < 2:
        raise ValueError("invalid degree")
    if set(raw) != {'AABB', 'ABAB'}:
        raise ValueError("need both skeletons")
    weighted = []
    for key, weight in (('AABB', 2), ('ABAB', 1)):
        double, simple, rational, zeta = raw[key]
        divisor = Q(weight, 128 * 4**n)
        weighted.append({(-2, '1'): divisor*double, (-1, '1'): divisor*simple,
                         (0, '1'): divisor*rational, (0, 'zeta3'): divisor*zeta})
    return sum_terms(*weighted)


def distinct(pairs):
    out = dict(pairs)
    if len(out) != len(pairs):
        raise ValueError("duplicate key")
    return out


def read_claim(claim):
    """Read the Laurent outputs. Full replay checks the reduction separately."""
    if set(claim) != {'AABB', 'ABAB'}:
        raise ValueError("expected both skeletons")
    result = {}
    for key, data in claim.items():
        if type(data['through']) is not int or data['through'] != 0:
            raise ValueError("expected expansion through finite order")
        values = data['overGammaCubed']
        if (set(values) != {'-2','-1','0'} or set(values['-2']) != {'1'}
                or set(values['-1']) != {'1'} or set(values['0']) != {'1','zeta3'}):
            raise ValueError("unexpected Laurent support")
        pieces = values['-2']['1'], values['-1']['1'], values['0']['1'], values['0']['zeta3']
        if not all(isinstance(v, str) and str(Q(v)) == v for v in pieces):
            raise ValueError("expected reduced fractions")
        result[key] = tuple(map(Q, pieces))
    return result


def on_shell(n, rows, lower):
    one, two = lower
    if two[0]+(4-4*n)*U[0]*one[0] != 0:
        raise ArithmeticError("uncancelled two-loop pole")
    bare = project(n, rows)
    ct = correction(n, one, two)
    total = sum_terms(bare, ct)
    if any(power for power, _ in total):
        raise ArithmeticError(f"uncancelled three-loop pole at n={n}: {total}")
    return {term: value for (_, term), value in total.items()}


def heat(n):
    """Unweighted snapshots from the coordinate-space kernel."""
    data = BLIND[n]
    rows = {key: tuple(map(Q, data[name].split()))
            for key, name in (('AABB', 'A'), ('ABAB', 'X'))}
    expected = tuple(map(Q, data['combined'].split()))
    weighted = project(n, rows)
    if expected != tuple(weighted.get(k, 0) for k in
                         ((-2,'1'),(-1,'1'),(0,'1'),(0,'zeta3'))):
        raise ArithmeticError("the separately recorded skeleton sum does not agree")
    return rows


def load(n):
    path = ROOT / 'masters' / f'z{n}.first.json'
    return read_claim(json.loads(path.read_text(), object_pairs_hook=distinct))


def matched(n):
    """Return all three finite coefficients in stripped units for 2n photons."""
    if type(n) is not int or n not in BLIND:
        raise ValueError(f"no complete pair of skeletons at n={n}")
    raw = heat(n)
    if n in MOMENTUM and load(n) != raw:
        raise ArithmeticError("coordinate and momentum results disagree")
    one, two, finite = batch(n)[n]
    return one[0], finite, on_shell(n, raw, (one,two))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', choices=sorted(BLIND), default=2)
    n = parser.parse_args().n
    _, _, result = matched(n)
    if n in MOMENTUM:
        print("Bare input checked against both stored derivations")
    else:
        print("Bare input from the stored heat-kernel calculation only")
    print(f"n={n}  multiply by −a²/(8π²) for [z^{n}] L³/m⁴")
    for term in sorted(result):
        print(f"  {term:>8}  {result[term]}")


if __name__ == '__main__':
    main()
