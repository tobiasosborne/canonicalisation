"""One ABAB circuit. Cartesian Clifford matrices and cofactors rooted at vertex 0.

The physical mode calculation imports no other research modules. Gamma matrices
are signed permutations with phases i**power. Label the first two planes by the
two low bits of a spin state. The remaining bits supply spectator axes.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product

AXES = range(4)
EDGES = ((0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3))
D = tuple(tuple(int(i == k) - int(j == k) for k in (1, 2, 3)) for i, j in EDGES)
SINGLES = tuple((p,) for p in combinations(AXES, 2))
DOUBLES = tuple(((0, i), tuple(sorted({1, 2, 3} - {i}))) for i in (1, 2, 3))
MATCHINGS = ((),) + SINGLES + DOUBLES


def cofactor(matrix, i, j):
    a, b = (i+1) % 3, (i+2) % 3
    c, d = (j+1) % 3, (j+2) % 3
    return matrix[a][c]*matrix[b][d] - matrix[a][d]*matrix[b][c]


def minor(mark, weights, phase):
    """det M or D_i^t adj(M) D_j. All six conductances may be specified."""
    matrix = [[0, -phase, 0], [phase, 0, -phase], [0, phase, 0]]
    for value, row in zip(weights, D, strict=True):
        if value:
            for a, b in product(range(3), repeat=2):
                matrix[a][b] += value*row[a]*row[b]
    if not mark:
        return sum(matrix[0][j]*cofactor(matrix, 0, j) for j in range(3))
    i, j = mark
    return sum(D[i][a]*D[j][b]*cofactor(matrix, b, a)
               for a, b in product(range(3), repeat=2))


def phase_sign(power):
    """Remove pairs of i's. Residual parity is handled separately."""
    return -1 if power % 4 >= 2 else 1


def projector(mu, nu, charge):
    """Phase of a nonzero entry of I + charge*iJ on a physical plane."""
    if mu == nu:
        return 0
    return charge if mu % 2 == 0 else -charge


@cache
def covariance(i, j, mu, nu):
    """Physical Wick term without U or the common divisor 16.

    At b=1 choose a frequency on each unmarked segment. Affinity in H
    replaces H by that sign. Evaluate the two photon conductances at
    the corners of the unit square and difference to recover their powers.
    """
    out = defaultdict(int)
    left, right = sorted(set(AXES) - {i, j})
    for q, l, r in product((-1, 1), repeat=3):
        power = projector(mu, nu, q)
        freq = [0]*4
        freq[i], freq[j], freq[left], freq[right] = q, -q, l, r
        poly = {}
        for x, y in product(range(2), repeat=2):
            weights = [0, 0, 0, 0, x, y]
            weights[left], weights[right] = l, r
            poly[x, y] = minor((i, j), weights, q)
        # Multiplication by uv reverses both conductance exponents.
        for a, c in product(range(2), repeat=2):
            coeff = sum((-1)**(x+y+a+c)*poly[x, y]
                        for x in range(2-a) for y in range(2-c))
            key = a, c, tuple(freq), power % 2
            out[key] += coeff*l*r*phase_sign(power)
    return tuple((key, value) for key, value in out.items() if value)


@cache
def gamma(mu, state):
    """Jordan-Wigner representation, returning new state and exponent of i."""
    j = mu//2
    sign = (state & ((1 << j)-1)).bit_count()
    return state ^ (1 << j), 2*sign + (mu % 2)*(1+2*((state >> j) & 1))


def spin_words(pairs):
    """Trace independently of the scalar covariance. Slashes are Cartesian."""
    table = defaultdict(int)
    entries = [(a, b) for a, b in product(AXES, repeat=2) if a//2 == b//2]
    for slots in product(entries, repeat=len(pairs)):
        slash = {}
        for (i, j), (a, b) in zip(pairs, slots, strict=True):
            slash[i], slash[j] = a, b
        for mu, nu, init in product(AXES, repeat=3):
            state, power = init, 0
            freq = [0]*4
            for i in reversed(AXES):
                freq[i] = 2*state.bit_count()-2
                if i in slash:
                    state, phase = gamma(slash[i], state)
                    power += phase
                state, phase = gamma((mu, nu)[i % 2], state)
                power += phase
            if state != init:
                raise ArithmeticError("open Clifford word")
            table[slots, tuple(freq), power % 2] += phase_sign(power)
    return table


def modes():
    """Return exact weights by rank, powers of u,v and four arc frequencies."""
    sums = defaultdict(int)
    for pairs in MATCHINGS:
        for (slots, spin, parity), coefficient in spin_words(pairs).items():
            if not coefficient:
                continue
            terms = [covariance(*p, *slot) for p, slot in zip(pairs, slots, strict=True)]
            for choices in product(*terms):
                a = c = 0
                freq = list(spin)
                weight, power = coefficient, parity
                for (u, v, shifts, phase), value in choices:
                    weight *= value
                    a += u
                    c += v
                    power += phase
                    for j in AXES:
                        freq[j] += shifts[j]
                x, y, z, t = freq
                vec = sum(freq), x-y-z+t, x+y-z-t, x-y+z-t
                if power % 2 or any(i % 2 for i in vec):
                    raise ArithmeticError("nonreal mode or nonintegral frequency")
                key = len(pairs), a, c, *(i//2 for i in vec)
                sums[key] += weight*phase_sign(power)
    return {i: Fraction(v, 16**i[0]) for i, v in sums.items() if v}
