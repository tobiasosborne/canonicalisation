"""Reconstruct the ultraviolet data of ABAB independently of spin_routes.

Functions in this module take any producer data as arguments. The analytic
densities and the restoration formula are in subtraction/README.md.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from cartesian import AXES, D, MATCHINGS, gamma, minor, phase_sign, projector


def hard_pair(internal):
    i, j = internal
    return tuple(sorted((internal, (3-i-j, 3))))


def expected(d):
    """Generic-d Clifford calculation. Keep even the zero entries at d=4."""
    m = d-2
    table = {}
    for pair in combinations(range(3), 2):
        crossed = pair == (0, 2)
        single = -d*(d*d-6*d+4) if crossed else d*m*m
        double = m*(d*d-10*d+8) if crossed else -m**3
        both = hard_pair(pair)
        for f in (-2, 0, 2):
            table[(pair,), f, None] = Q(single, 2 if f else 1)
            table[both, f, True] = Q((d-4)*double, 4 if f else 2)
        for f in (-1, 1):
            table[both, f, False] = 2*double
    return table


def long_choices(d):
    # The last segment has no slash, a physical slash, or a spectator
    # slash. Only the physical projection carries a factor (I+q iJ)/2.
    yield None, None, None, 0
    for b in AXES:
        for c in (b, b ^ 1):
            for q in (-1, 1):
                yield False, b, c, q
    for b in range(4, d):
        yield True, b, b, 0


def cartesian_trace(d):
    """Trace the parent at zero short times on all spin states in dimension d."""
    states = 1 << ((d+1)//2)
    sums = defaultdict(int)
    for pair in combinations(range(3), 2):
        i, j = pair
        for spec, b, c, q in long_choices(d):
            wick = (pair,) if spec is None else hard_pair(pair)
            phase = projector(b, c, q) if q else 0
            # Work with a common Wick/projector divisor of eight.
            factor = 4 if spec is None else 2 if spec else 1
            for mu, nu, a in product(range(d), repeat=3):
                slash = [b, b, b, c]
                slash[i] = slash[j] = a
                word = [c, nu, slash[2], mu, slash[1], nu, slash[0], mu]
                for init in range(states):
                    state, power = init, phase
                    for slot in word:
                        if slot is not None:
                            state, shift = gamma(slot, state)
                            power += shift
                    if state != init or power % 2:
                        raise ArithmeticError("invalid parent Clifford contraction")
                    freq = 2*(init & 3).bit_count()-2-q
                    sums[wick, freq, spec] += factor*phase_sign(power)
    # tr 1 = 4 also for spectator dimensions. At d=4 there is no
    # spectator axis to enumerate, so this comparison uses nonzero support.
    return {key: Q(4*weight, 8*states) for key, weight in sums.items() if weight}


def compare_routes(routes):
    """Check all 24 signed frequency and slash-type keys at five dimensions."""
    for d in range(4, 9):
        out = defaultdict(int)
        for (blocks, pairs), freq in routes.items():
            if not pairs or (len(pairs) == 1 and pairs[0][1] == 3):
                continue
            if not 0 <= blocks <= 4:
                raise ValueError("unexpected spectator degree")
            wick = tuple((a, b) for a, b, _ in pairs)
            spec = next((q == 0 for _, b, q in pairs if b == 3), None)
            count = prod(d-4-j for j in range(blocks))
            for s, w in freq.items():
                out[wick, s[-1], spec] += Q(count*w, 2**len(pairs))
        if dict(out) != expected(d):
            raise ArithmeticError(f"incomplete or incorrect signed parent trace at d={d}")


def mask_table(mark):
    """Finite differences of the conductances and quadratic phase interpolation.

    A bit in a returned mask denotes a factor of the corresponding time.
    """
    values = {}
    for mask in range(64):
        weights = [(mask >> i) & 1 for i in range(len(D))]
        z, p, m = (minor(mark, weights, q) for q in (0, 1, -1))
        if (p-m) % 2:
            raise ArithmeticError("nonintegral phase coefficient")
        values[mask] = [z, (p-m)//2, (p+m)//2-z]
    for i in range(6):
        for mask in range(64):
            if (mask >> i) & 1:
                for j in range(3):
                    values[mask][j] -= values[mask ^ (1 << i)][j]
    terminals = sum(1 << i for i in mark)
    data = {}
    for mask, row in values.items():
        for j, c in enumerate(row):
            if c:
                if mask & terminals or mask.bit_count()+j != (2 if mark else 3):
                    raise ArithmeticError("invalid rooted cofactor")
                data[63-mask-terminals, j] = c
    return data


def all_masks():
    return {p: mask_table(p) for p in ((), *combinations(AXES, 2))}


def compare_minors(data, minors):
    """Check every signed coefficient of the other root's minors."""
    for mark, wanted in data.items():
        poly = defaultdict(int)
        for w, power, selected in minors("X", mark or None):
            absent = set(range(6)) - set(mark) - set(selected)
            poly[sum(1 << i for i in absent), power] += w
        if poly != wanted:
            raise ArithmeticError(f"rooted minor mismatch for {mark}")


# Leading forms sD, -sC, -sA, sb, -P, -Q, R, in a,b,c,t,u,v bit order.
PARENT = {
    (): {13: 1, 41: 1, 28: 1, 56: 1, 11: 1, 26: 1, 14: 1, 42: 1},
    (0, 1): {12: -1, 40: -1},
    (1, 2): {9: -1, 24: -1},
    (0, 2): {10: 1},
    (2, 3): {33: -1, 48: -1, 34: -1, 3: -1},
    (0, 3): {20: -1, 48: -1, 18: -1, 6: -1},
    (1, 3): {5: 1, 48: -1},
}


def leading(poly, face):
    degree = min((m & face).bit_count() for m, _ in poly)
    return {(m, q): z for (m, q), z in poly.items() if (m & face).bit_count() == degree}


def faces(data):
    """All 63 nonempty short sets and ten partial matchings, including phases."""
    seen = set()
    for face in range(1, 64):
        all_e = face & 15 == 15
        vals = {key: min((m & face).bit_count()-q*all_e for m, q in poly)
                for key, poly in data.items()}
        zero = min((m & face).bit_count() for m, q in data[()] if q == 0)
        if vals[()] != zero:
            raise ArithmeticError("phase lowered determinant valuation")
        for pairs in MATCHINGS:
            margin = (face.bit_count()-(2+len(pairs))*zero
                      + sum(vals[p] for p in pairs)+4*all_e)
            if margin < 0:
                raise ArithmeticError("negative UV margin")
            if margin == 0:
                seen.add(face)
                if not any(all((face >> i) & 1 for i in pair) for pair in pairs):
                    raise ArithmeticError("missing internal hard pair")
    if seen != {19, 38, 28, 41, 62, 61, 59, 55}:
        raise ArithmeticError("wrong set of logarithmic faces")
    for p, want in PARENT.items():
        if leading(data[p], 55) != {(mask, 0): z for mask, z in want.items()}:
            raise ArithmeticError(f"incorrect parent polynomial for {p}")
