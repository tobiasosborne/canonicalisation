"""Consume bare scalar terms and emit coefficients before and after the Laurent expansion."""
import argparse
from fractions import Fraction as F
import json
from math import comb
from pathlib import Path
import sys

from rational import d, Rat
from reduce import reduce_terms, solve


# N/T through e^6. Schröder and Vuorinen, hep-ph/0503209, (6.13).
# L=log(2), a_n=Li_n(1/2). Keys denote monomials, including the unit.
MASSIVE = (
    {'1': -2}, {'1': F(-5,3)}, {'1': F(-1,2)}, {'1': F(103,12)},
    {'1': F(7*163,24), 'zeta3': F(-7*128,24)},
    {'1': F(9055,48), 'pi^4': F(136,45), 'pi^2*L^2': F(32,3), 'L^4': F(-32,3),
     'zeta3': -168, 'a4': -256},
    {'1': F(63517,96), 'L^5': F(64,5), 'L^4': -48, 'pi^2*L^3': F(-64,3),
     'pi^2*L^2': 48, 'pi^4*L': F(-272,15), 'pi^4': F(68,5), 'zeta3': F(-1876,3),
     'zeta5': 1240, 'a4': -1152, 'a5': -1536},
)

# M/T is a rational function times this product of unit-argument Gammas.
GAMMAS = (
    {'1': 1}, {}, {}, {'zeta3': 8}, {'pi^4': F(-2,5)}, {'zeta5': 144},
    {'zeta3^2': 32, 'pi^6': F(-4,7)},
)
e = (4-d)/2
MIXED = -2*(1-e)*(1-e)*(1-4*e) / (3*(1-3*e)*(2-3*e)*(1-2*e))
CUBE = (e*(e-1))*(e*(e-1))*(e*(e-1))


def shift(p):
    """Return valuation and leading-unit polynomial of p(4-2e) for p nonzero."""
    q = [sum(a*comb(i,k)*4**(i-k) for i,a in enumerate(p) if i >= k)*(-2)**k
         for k in range(len(p))]
    order = next(i for i, a in enumerate(q) if a)
    return order, q[order:]


def series(x, through):
    if not x:
        return {}
    a, p = shift(x.num)
    b, q = shift(x.den)
    out = {}
    for i in range(through-a+b+1):
        t = p[i] if i < len(p) else 0
        for j in range(1, min(i+1, len(q))):
            t -= q[j]*out[i+a-b-j]
        out[i+a-b] = F(t, q[0])
    return out


def laurent(value, through=0):
    """Exact coefficients of the integral divided by Gamma(1+e)^3."""
    t,m,n = value
    out = {}
    for name, coefficient, table in [('T', t, None), ('M', m*MIXED, GAMMAS), ('N', n, MASSIVE)]:
        for i, r in series(coefficient/CUBE, through).items():
            if table is not None and through-i >= len(table):
                raise ValueError(f"{name}/T needed through epsilon^{through-i}, table ends at 6")
            for j, entry in enumerate(({'1': 1},) if table is None else table[:through-i+1]):
                part = out.setdefault(i+j, {})
                for monomial, factor in entry.items():
                    part[monomial] = part.get(monomial, F(0)) + r*factor
    return {i: {m: f for m, f in v.items() if f} for i,v in sorted(out.items()) if any(v.values())}


def result(terms, through):
    value = reduce_terms(terms)
    obj = {'terms': len(terms), 'masters': value.json()}
    if through is not None:
        obj['through'] = through
        obj['overGammaCubed'] = {i: {m: str(c) for m,c in part.items()}
                                  for i,part in laurent(value, through).items()}
    return obj


def evaluate(data, through=0):
    if type(data) is list:
        return result(data, through)
    if type(data) is not dict or not data or not set(data) <= {'AABB', 'ABAB'}:
        raise ValueError("expected an array or an object keyed by AABB and/or ABAB")
    return {k: result(v, through) for k,v in data.items()}


def distinct(pairs):
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("duplicate JSON key")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON path or - for stdin')
    opts = parser.add_mutually_exclusive_group()
    opts.add_argument('--masters-only', action='store_true')
    opts.add_argument('--through', type=int, default=0, help='last epsilon exponent, default 0')
    args = parser.parse_args()
    raw = sys.stdin.read() if args.input == '-' else Path(args.input).read_text()
    try:
        data = json.loads(raw, object_pairs_hook=distinct)
        value = evaluate(data, None if args.masters_only else args.through)
    except (ValueError, ArithmeticError, RecursionError) as err:
        parser.error(str(err))
    print(json.dumps(value, indent=2))
    print(solve.cache_info(), file=sys.stderr)


if __name__ == '__main__':
    main()
