"""Exact on-shell matching of the one-electron-loop 1PI weak-field series.

Use epsilon triples after clearing a pole of order L-1 at L loops.
Keep 1, pi², zeta(3), pi² log(2) as formal symbols in the finite part.
"""
import argparse
from dataclasses import dataclass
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
MOMENT_TO = 8
COMPLETE_TO = 34
PROJECTED_TO = 50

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


def read_rows(path, last, header=None):
    """Read an entire pinned range of reduced fractions, with no gaps."""
    lines = path.read_text(encoding="ascii").splitlines()
    sep, size = (" ", 4) if header is None else (",", 3)
    if header is not None and (not lines or lines.pop(0) != header):
        raise ValueError(f"{path}: wrong column order")
    if len(lines) != last-1:
        raise ValueError(f"{path}: expected exactly orders 2..{last}")
    rows = {}
    for n, line in enumerate(lines, 2):
        fields = line.split(sep)
        if len(fields) != size+1 or fields[0] != str(n):
            raise ValueError(f"{path}: malformed or missing row {n}")
        row = tuple(map(Q, fields[1:]))
        if list(map(str, row)) != fields[1:]:
            raise ValueError(f"{path}: unreduced entry at row {n}")
        rows[n] = row
    return rows


@dataclass(frozen=True)
class Coefficient:
    """One labelled order in the stripped local effective Lagrangian."""
    n: int
    one: Q
    two: Q
    x_double: Q
    x_simple: Q
    x_rational: Q | None
    offset: Q
    zeta: Q
    pi2: Q
    pi2_log2: Q

    @property
    def weight(self):
        return Q(1, 128 * 4**self.n)

    def finite(self):
        if self.x_rational is None:
            raise ValueError(f"missing crossed rational coefficient at n={self.n}")
        return {'1': self.offset+self.weight*self.x_rational,
                'zeta3': self.zeta, 'pi^2': self.pi2, 'pi^2*L': self.pi2_log2}


def assemble(n, lower, adjacent, projections, crossed):
    """Check both skeletons and the lower-loop controls before assembly."""
    one, two, finite = lower
    scale = 4**n
    p = 4-4*n
    g = p*one[0]
    if (two[0] != 3*g/4 or
            two[1] != finite + (p-Q(3, 2))*one[0] + 3*p*one[1]/4):
        raise ArithmeticError(f"inconsistent lower loops at n={n}")

    # Independent consequences of the local UV rule, without finite X.
    xd = scale*24*g
    xs = scale*(64*finite+20*g-48*one[0]+24*p*one[1])
    ad = scale*(18*p-12)*g
    a_s = scale*((48*p-32)*finite+(48*p-151)*g+24*one[0]+(18*p-12)*p*one[1])
    if adjacent[:2] != (ad, a_s) or adjacent[3] != 32*scale:
        raise ArithmeticError(f"adjacent projection disagrees at n={n}")

    mixed, banana, xz = projections
    if mixed != -8*scale-16*(n+1)*scale*g or xz != 8*mixed+7*banana:
        raise ArithmeticError(f"inconsistent master projections at n={n}")
    ct = correction(n, one, two)
    if (xd+2*ad != -128*scale*ct.get((-2, '1'), 0) or
            xs+2*a_s != -128*scale*ct.get((-1, '1'), 0)):
        raise ArithmeticError(f"pole predictions disagree at n={n}")
    offset = ct.get((0, '1'), Q()) + adjacent[2]/(64*scale)
    zeta = 7*banana/(128*scale) - (n+Q(7, 4))*g
    row = Coefficient(n, one[0], finite, xd, xs,
                      None if crossed is None else crossed[2],
                      offset, zeta, -5*g/16, g/2)
    if crossed is not None:
        if (crossed[:2], crossed[3]) != ((xd, xs), xz):
            raise ArithmeticError(f"crossed projection disagrees at n={n}")
        raw = {'AABB': adjacent, 'ABAB': crossed}
        if n in BLIND and heat(n) != raw:
            raise ArithmeticError(f"direct coordinate-space result disagrees at n={n}")
        if n in MOMENTUM and load(n) != raw:
            raise ArithmeticError(f"momentum result disagrees at n={n}")
        if row.finite() != on_shell(n, raw, (one,two)):
            raise ArithmeticError(f"direct matching disagrees at n={n}")
    return row


def coefficients():
    """Rebuild the sequence and cross-check every overlapping input."""
    a = read_rows(ROOT/'adjacent'/'bare.txt', PROJECTED_TO)
    x = read_rows(ROOT/'exchange'/'bare.txt', MOMENT_TO)
    stream = read_rows(ROOT/'matching'/'streamed.csv', COMPLETE_TO, "n,Xd,Xs,Xr")
    cuts = read_rows(ROOT/'crossed'/'coefficients.csv', PROJECTED_TO,
                     "n,G_lead,B_lead,X_zeta3")
    if not set(MOMENTUM) <= BLIND.keys() <= x.keys() <= stream.keys() <= a.keys():
        raise ValueError("inconsistent coverage of the lower orders")
    for n, raw in stream.items():
        if n in x and raw != x[n][:3]:
            raise ArithmeticError(f"stream and direct moments disagree at n={n}")
        if n not in x:
            # The rational stream deliberately leaves the period to the cuts.
            x[n] = (*raw, cuts[n][2])
    return {n: assemble(n, lower, a[n], cuts[n], x.get(n))
            for n, lower in batch(PROJECTED_TO).items()}


def matched(n):
    """Return all three finite coefficients, refusing any uncomputed input."""
    if type(n) is not int or not 2 <= n <= COMPLETE_TO:
        raise ValueError(f"no complete pair of skeletons at n={n}")
    row = coefficients()[n]
    return row.one, row.two, row.finite()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', default=2)
    parser.add_argument('--partial', action='store_true',
                        help="allow a formula containing the unknown crossed rational")
    args = parser.parse_args()
    n = args.n
    limit = PROJECTED_TO if args.partial else COMPLETE_TO
    if not 2 <= n <= limit:
        parser.error(f"choose a pair count from 2 to {limit}")
    row = coefficients()[n]
    if n in MOMENTUM:
        print("Input from momentum space, direct moments and fixed dimensions")
    elif n in BLIND:
        print("Input from direct moments and fixed dimensions")
    elif n <= MOMENT_TO:
        print("Input from fixed dimensions and the crossed projection")
    elif n <= COMPLETE_TO:
        print("Input from the scaled scalar stream and the crossed projection")
    else:
        print("Input from the adjacent trace and the crossed projection")
    print(f"n={n}  multiply by −a²/(8π²) for [z^{n}] L³/m⁴")
    if row.x_rational is None:
        print("PARTIAL — X_rational is unknown")
        print(f"  rational  {row.offset} + X_rational * {row.weight}")
        print(f"     zeta3  {row.zeta}\n      pi^2  {row.pi2}\n    pi^2*L  {row.pi2_log2}")
    else:
        for term, value in row.finite().items():
            print(f"  {term:>8}  {value}")


if __name__ == '__main__':
    main()
