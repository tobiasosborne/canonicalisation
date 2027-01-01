"""Generate closed statements only from integer data. Run through Lean --stdin."""
from fractions import Fraction
import json
from math import lcm
from pathlib import Path


def jet(values, den):
    xs = [x*den for x in values]
    if any(x.denominator != 1 for x in xs):
        raise ValueError("noninteger scaled entry")
    return "⟨" + ",".join(str(int(x)) for x in xs) + "⟩"


def array(values):
    if type(values) is not list or not values or not all(type(x) is int for x in values):
        raise ValueError("nonintegral coefficient")
    return str(values)


def statement(name, claim):
    weights = []
    for key in 'TMN':
        weight = claim['masters'][key]
        weights.append(f"(scaled {array(weight['num'])} {array(weight['den'])})")
    result = claim['overGammaCubed']
    if (claim['through'] != 0 or any(str(i) not in map(str, range(-4,1)) for i in result)
        or any(set(entry) - {'1','zeta3'} for entry in result.values())):
        raise ValueError("only powers -4..0 with rational and zeta3 entries supported")
    r,z = ([Fraction(result.get(str(i),{}).get(mono,'0')) for i in range(-4,1)]
           for mono in ('1','zeta3'))
    den = lcm(*(x.denominator for x in r+z))
    print(f"theorem {name} : check")
    print("  " + "\n  ".join(weights))
    print(f"  {den} {jet(r,den)} {jet(z,den)} = true := by decide +kernel")


if __name__ == '__main__':
    print(Path('Finite.lean').read_text())
    print('open FinitePart\nset_option maxRecDepth 8192')
    for n in (2,3,4):
        data = json.loads(Path(f'z{n}.first.json').read_text())
        for topology in ('AABB','ABAB'):
            statement(f'bare_{topology}_{n}', data[topology])
