"""Join regulated results before Laurent expansion. No numerical samples."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

from match import MOMENTUM, ROOT, distinct, heat, load
from export import arrays
from predictions import BLIND
from reduce import integrate

DIR = Path(__file__).resolve().parent
SECTORS = {'A': 'AABB', 'X': 'ABAB'}
CHANNELS = '1', 'G', 'B'


def checked(raw):
    if not isinstance(raw, (tuple,list)) or len(raw) != 2:
        raise ValueError("expected a rational function")
    for arr in raw:
        if type(arr) is not list or not arr or not all(type(a) is int for a in arr):
            raise ValueError("expected integer coefficient arrays")
        if len(arr) > 1 and not arr[-1]:
            raise ValueError("trailing zero")
    if not any(raw[1]):
        raise ZeroDivisionError("identically zero denominator")
    return raw[0], raw[1]


def add(*ps):
    out = [0]*max(map(len, ps))
    for p in ps:
        for i, x in enumerate(p):
            out[i] += x
    return out


def mul(*ps):
    out = [1]
    for p in ps:
        coeff = [0]*(len(p)+len(out)-1)
        for i, x in enumerate(out):
            for j, y in enumerate(p):
                coeff[i+j] += x*y
        out = coeff
    return out


def shift(p):
    """Horner evaluation at d = 4 - 2 epsilon."""
    out = [p[-1]]
    for x in reversed(p[:-1]):
        out = add([x], mul([4,-2], out))
    return out


def compare(weights, channels):
    """Cross-multiply in Z[epsilon]. No gcd or division required."""
    (t,dt),(m,dm),(n,dn) = (tuple(map(shift, checked(pair))) for pair in weights)
    (p,dp),(q,dq),(v,dv) = map(checked,channels)
    e3 = [0,0,0,1]
    cube = mul(e3, [-1,1], [-1,1], [-1,1])
    d = mul([3], [-1,1], [-1,2], [-2,3], [-1,3])
    mt = mul([-2], [1,-1], [1,-1], [1,-4])
    md = mul([3], [1,-3], [2,-3], [1,-2])
    pairs = (
        (mul(dp, add(mul(t,dn,e3,d), mul(n,dt,cube,[12,-44]))), mul(p,dt,dn,cube,e3,d)),
        (mul(dq,m,mt), mul(q,dm,md,cube)),
        (mul(dv,n,[0,32]), mul(v,dn,d)),
    )
    for name, (left,right) in zip(CHANNELS,pairs):
        if any(add(left,[-x for x in right])):
            raise ArithmeticError(f"different regulated answers in channel {name}")


def jet(pair, first):
    """Read through finite order, requiring the indicated pole bound."""
    p,r = checked(pair)
    k = next(i for i,x in enumerate(r) if x)
    if any(p[:max(0,k+first)]):
        raise ArithmeticError("pole exceeds the supported order")
    out = {}
    for i in range(first,1):
        a = p[k+i] if 0 <= k+i < len(p) else 0
        out[i] = (Q(a) - sum(c*out.get(i-j,0) for j,c in enumerate(r[k+1:],1))) / r[k]
    return out


def project(row):
    """G = 1 + 8 Z epsilon^3 + ... and B = 7 Z + ... ."""
    p,q,v = row
    a,b,c = jet(p,-3), jet(q,-3), jet(v,0)
    if a[-3]+b[-3]:
        raise ArithmeticError("unexpected cubic pole")
    return a[-2]+b[-2], a[-1]+b[-1], a[0]+b[0], 8*b[-3]+7*c[0]


def fetch(n):
    rows = json.loads((DIR/'channels'/f'z{n}.json').read_text(), object_pairs_hook=distinct)
    if set(rows) != set(SECTORS) or any(set(x) != set(CHANNELS) for x in rows.values()):
        raise ValueError("expected two complete sectors")
    return {k:tuple(checked(x[ch]) for ch in CHANNELS) for k,x in rows.items()}


def emit(n, sector, pairs):
    # Only integer lists can enter the generated Lean statements.
    print(f"theorem regulated_{sector}_{n} : verify")
    for pair in pairs:
        p,q = checked(pair)
        print(f"  ({p}, {q})")
    print("  = true := by decide +kernel")


def replay(n, regenerate=False, lean=False):
    coeffs = fetch(n)
    expected = heat(n)
    if n in MOMENTUM:
        path = ROOT/'masters'/f'z{n}.first.json'
        claims = json.loads(path.read_text(), object_pairs_hook=distinct)
        if load(n) != expected:
            raise ArithmeticError(f"saved results disagree for {n=}")
    for sector, key in SECTORS.items():
        row = coeffs[sector]
        if project(row) != expected[key]:
            raise ArithmeticError(f"bad position-space finite part at {sector}, {n=}")
        if regenerate:
            fresh = arrays(integrate(sector,n))
            if row != tuple(checked(fresh[ch]) for ch in CHANNELS):
                raise ArithmeticError(f"regenerated channels disagree at {sector}, {n=}")
        if n in MOMENTUM:
            masters = claims[key]['masters']
            if set(masters) != set("TMN"):
                raise ValueError("expected T,M,N")
            weights = tuple(checked([masters[j]['num'],masters[j]['den']]) for j in "TMN")
            compare(weights,row)
            if lean:
                emit(n, sector, weights+row)
        if not lean:
            kind = 'equal master coefficients' if n in MOMENTUM else 'position-space projection'
            print(f"{2*n} photons {key} | {kind} verified", flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('orders', type=int, nargs='*')
    parser.add_argument('--regenerate', action='store_true', help='rebuild every selected integral')
    parser.add_argument('--lean', action='store_true', help='emit the closed equalities')
    args = parser.parse_args()
    orders = args.orders or sorted(MOMENTUM if args.lean else BLIND)
    if args.lean:
        print("import Bridge\nopen QED.Bridge\nset_option maxRecDepth 8192")
    for n in orders:
        if n not in BLIND or (args.lean and n not in MOMENTUM):
            parser.error(f"unsupported order {n}")
        replay(n, args.regenerate, args.lean)
