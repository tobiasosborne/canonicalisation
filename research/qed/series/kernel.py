"""One massive spinor circuit in a self-dual field. See README for factors.

Polynomial keys (k,w) denote b**k exp(w*b), permitting negative k.
Use positive integer or rational times, not floats. Standalone stdlib.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import factorial, prod

PAIRS = {"A": ((0, 1), (2, 3)), "X": ((0, 2), (1, 3)), "two": ((0, 1),)}
ONE = {(0, 0): 1}


def mul(p, q):
    out = defaultdict(int)
    for (k, w), x in p.items():
        for (j, f), y in q.items():
            out[k+j, w+f] += x*y
    return {i: x for i, x in out.items() if x}


def add(out, p, a=1):
    for i, x in p.items():
        out[i] = out.get(i, 0) + a*x
        if not out[i]:
            del out[i]


def jet(p, degree):
    """Expand a regular Laurent exponential polynomial through b**degree."""
    if degree < 0:
        raise ValueError("negative order")
    low = min([0] + [k for k, _ in p])
    result = [0]*(degree+1-low)
    rows = defaultdict(list)
    for (k, w), a in p.items():
        rows[k].append((w, a))
    for k, row in rows.items():
        moment = [a for w, a in row]
        freq = [w for w, a in row]
        for j in range(degree-k+1):
            result[j+k-low] += Q(sum(moment), factorial(j))
            moment = [x*w for x, w in zip(moment, freq)]
    if any(result[:-low]):
        raise ValueError("nonremovable Laurent pole")
    return result[-low:]


def conv(p, q):
    return [sum(p[j]*q[i-j] for j in range(i+1)) for i in range(len(p))]


def divide(p, q):
    if not q[0]:
        raise ValueError("zero leading denominator")
    out = []
    for i, x in enumerate(p):
        out.append((x-sum(y*q[i-j] for j, y in enumerate(out)))/Q(q[0]))
    return out


def matching(vertices):
    """All partial matchings, including isolated vertices (mass terms)."""
    if not vertices:
        yield ()
        return
    i, *tail = vertices
    yield from matching(tail)
    for a, j in enumerate(tail):
        for rest in matching(tail[:a]+tail[a+1:]):
            yield ((i, j),) + rest


def colours(n, used=2):
    if n == 0:
        yield (), used-2
        return
    for c in range(used+1):
        for more, blocks in colours(n-1, max(used, c+1)):
            yield (c,) + more, blocks


@cache
def spin_routes(sector):
    """(spectator blocks, covariances) -> spin frequencies -> integer weight."""
    chords = PAIRS[sector]
    m = 2*len(chords)
    routes = defaultdict(Counter)
    for wick in matching(list(range(m))):
        arcs = tuple((2*i, 2*j) for i, j in chords) + tuple(
            (2*i+1, 2*j+1) for i, j in wick)
        for colour, blocks in colours(len(arcs)):
            flips = {}
            crossings = 0
            for a, (i, j) in enumerate(arcs):
                flips[i] = flips[j] = a
                for c, (k, l) in enumerate(arcs[:a]):
                    if colour[a] != colour[c] and (i < k < j < l or k < i < l < j):
                        crossings += 1
            weight = (-1)**crossings * 2**sum(c < 2 for c in colour)
            for start in product((-1, 1), repeat=2):
                state = list(start)
                charges = [0]*len(arcs)
                spin = [0]*m
                for p in reversed(range(2*m)):
                    if p % 2:
                        spin[p//2] = sum(state)
                    if p not in flips or colour[flips[p]] >= 2:
                        continue
                    a = flips[p]
                    c = colour[a]
                    if p == arcs[a][1]:
                        charges[a] = state[c]
                    elif state[c] != -charges[a]:
                        break
                    state[c] *= -1
                else:
                    assert tuple(state) == start
                    cov = []
                    for (i, j), q in zip(wick, charges[len(chords):]):
                        cov.append((i, j, q))
                        # (H_i+qb) S_i and (H_j-qb) S_j shift the spin.
                        spin[i] += q
                        spin[j] -= q
                    routes[blocks, tuple(cov)][tuple(spin)] += weight
    return {r: {s: w for s, w in freq.items() if w}
            for r, freq in routes.items() if any(freq.values())}


def incidence(i, j, m):
    return [int(i == a)-int(j == a) for a in range(m-1)]


@cache
def minors(sector, mark=None):
    """Leibniz formula with rank-one terms labelled. Root at vertex m−1."""
    chords = PAIRS[sector]
    m = 2*len(chords)
    circle = [(i, (i+1) % m) for i in range(m)]
    edges = [incidence(i, j, m) for i, j in circle+list(chords)]
    entries = defaultdict(list)
    for i, j in circle:
        entries[i, j].append((-1, -1))  # coefficient of +q*b
        entries[j, i].append((-1, 1))
    terms = [(a, v, v) for a, v in enumerate(edges)]
    if mark:
        i, j = mark
        terms.append((-2, edges[j], edges[i]))
    for a, u, v in terms:
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                if x*y:
                    entries[i, j].append((a, x*y))
    dest = Counter()
    for perm in permutations(range(m-1)):
        sign = (-1)**sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        for factors in product(*(entries[i, j] for i, j in enumerate(perm))):
            labels = sorted(a for a, x in factors)
            if labels.count(-2) == int(bool(mark)):
                dest[tuple(labels)] += sign*prod(x for a, x in factors)
    out = []
    for labels, weight in dest.items():
        if not weight:
            continue
        selected = tuple(k for k in labels if k >= 0)
        assert len(set(selected)) == len(selected)
        assert not mark or set(selected).isdisjoint(mark)
        out.append((weight, labels.count(-1), selected))
    return out


def cleared(sector, times, mark=None, q=1, phase=1):
    """2**m times U or its marked minor W, omitting endpoint exponentials."""
    m = 2*len(PAIRS[sector])
    out = {}
    for weight, k, selected in minors(sector, mark):
        a = weight*(phase*q)**k
        if mark:
            a *= 4
        p = {(k, 0): a}
        for i, t in enumerate(times):
            if i >= m:
                if i not in selected:
                    p = {h: x*t for h, x in p.items()}
            elif mark and i in mark:
                continue
            elif i in selected:
                p = mul(p, {(0, t): 1, (0, -t): 1})
            else:
                p = mul(p, {(-1, t): 1, (-1, -t): -1})
        add(out, p)
    return out


def short_u(sector, times):
    """Sew unmarked segments after selecting a subset of photon chords."""
    checked(sector, times)
    r = len(PAIRS[sector])
    s = times[:2*r]

    def S(x):
        return {(-1,x):1, (-1,-x):-1}

    def C(x):
        return {(0,x):1, (0,-x):1}

    total = sum(s)
    out = {}
    add(out,S(total),2**(2*r-1)*prod(times[2*r:]))
    for j,(i,k) in enumerate(PAIRS[sector]):
        t = sum(s[i:k])
        a = times[5-j] if r == 2 else 1
        add(out,mul(S(t),S(total-t)),a*2**(2*r-2))
    if sector == "A":
        add(out,mul(mul(S(s[0]),S(s[2])),S(s[1]+s[3])),2)
    if sector == "X":
        for i in range(4):
            q = ONE
            for j,t in enumerate(s):
                q = mul(q, C(t) if i == j else S(t))
            add(out,q)
    return out


def checked(sector, times):
    if sector not in PAIRS or len(times) != 3*len(PAIRS[sector]):
        raise ValueError("unknown sector or wrong number of times")
    if any(type(x) not in (int, Q) or x <= 0 for x in times):
        raise ValueError("times must be positive exact rationals")


def build(sector, times, phase=1):
    """Return scaled U and numerators by spectator blocks and Wick rank."""
    checked(sector, times)
    r = len(PAIRS[sector])
    U = cleared(sector, times, phase=phase)
    U0 = jet(U, 0)[0]

    @cache
    def wick_minor(i, j, q):
        p = cleared(sector, times, (i, j), q, phase)
        if q:
            return p
        return {(0, 0): jet(p, 0)[0]}

    nums = defaultdict(dict)
    for (blocks, pairs), freq in spin_routes(sector).items():
        p = Counter()
        for spin, weight in freq.items():
            p[0, sum(t*s for t, s in zip(times, spin))] += weight
        for i, j, q in pairs:
            p = mul(p, wick_minor(i, j, q))
        phys = sum(q != 0 for i, j, q in pairs)
        for _ in range(r-phys):
            p = mul(p, U)
        add(nums[blocks, len(pairs)], p, 2**(r-len(pairs))*U0**(r-len(pairs)+phys))
    return U, dict(nums)


def basis(sector, times, n, phase=1):
    """Jets through b^(2n), factoring U0^(-(d−4)/2), exp(−Σs) and loop factors."""
    if type(n) is not int or n < 0:
        raise ValueError("order must be a nonnegative integer")
    U, nums = build(sector, times, phase)
    r = len(PAIRS[sector])

    def even(p):
        v = jet(p, 2*n)
        if any(v[1::2]):
            raise ValueError("charge conjugation failed")
        return v[::2]

    u = even(U)
    den = conv(u, u)
    for _ in range(r):
        den = conv(den, u)
    scale = Q(2**(3*r), u[0]**r)
    return {(blocks, rank): [scale*x for x in divide(even(p), den)]
            for (blocks, rank), p in nums.items()}


def evaluate(table, spectators=0):
    """Specialise the polynomial in d−4, still without the spectator determinant."""
    if type(spectators) not in (int, Q):
        raise ValueError("spectator dimension must be exact")
    out = [0]*len(next(iter(table.values())))
    for (blocks, rank), row in table.items():
        factor = prod(spectators-i for i in range(blocks))
        for n, x in enumerate(row):
            out[n] += factor*x
    return out


if __name__ == "__main__":
    for name in PAIRS:
        count = len(PAIRS[name])
        for ts in [(1,)*(3*count), tuple(range(1, 3*count+1))]:
            rows = basis(name, ts, 2)
            print(name, ts, "K0, K2, K4", *(str(x) for x in evaluate(rows)))
            print("  K4 by spectator blocks", *(
                str(sum(v[2] for (c, _), v in rows.items() if c == i))
                for i in range(2*count+1)))
