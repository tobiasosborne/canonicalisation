"""Directed labelled circles with forward helicity momenta."""

from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "forests"))
from forests import words


def canonical(word):
    i = word.index(0)
    names = {}
    return tuple(x if x >= 0 else names.setdefault(x, ~len(names))
                 for x in word[i:]+word[:i])


def independent(k):
    """Distinguish both ends of each photon before forgetting their names."""
    for tail in permutations(range(1, 4+2*k)):
        yield canonical((0,) + tuple(x if x < 4 else 1-x//2 for x in tail))


def channel(word):
    chords = tuple(x for x in word if x < 0)
    if len(chords) < 4:
        return "box" if not chords else "sunset"
    return "ABAB" if chords[0] == chords[2] else "AABB"


PLUS = (0,1,0,1)
MIXED = (0,1,1,0)


def orbit(word, pol):
    """Opposite-pair permutations and charge conjugation, then reroot."""
    for s in (1, -1):
        for j in range(4):
            perm = tuple((s*x+j) % 4 for x in range(4))
            # The entire frame may exchange E and F. A partial exchange
            # changes the Gram matrix and hence the tensor projection.
            if len({pol[x]^pol[perm[x]] for x in range(4)}) != 1:
                continue
            w = tuple(perm[x] if x >= 0 else x for x in word)
            yield canonical(w)
            yield canonical(w[::-1])


def batches(k, pol=PLUS):
    if k not in (0, 1, 2):
        raise ValueError("expected zero, one or two internal photons")
    inventory = Counter(words(4, k))
    if (len(inventory) != (6, 60, 630)[k] or set(inventory.values()) != {1}
            or Counter(independent(k)) != Counter({w: (1, 2, 8)[k] for w in inventory})):
        raise ValueError("incomplete directed inventory")
    groups = defaultdict(list)
    for w in inventory:
        groups[min(orbit(w,pol))].append(w)
    for rep, members in groups.items():
        if set(members) != set(orbit(rep,pol)) or any(channel(w) != channel(rep) for w in members):
            raise ValueError("transport failed")
        yield rep, len(members)


def route(word):
    """Each outgoing electron line carries P[mask] + x*k + y*l."""
    chords = tuple(i for i in word if i < 0)
    mask = 1 if chords == (-1,-2,-2,-1) else 0
    x = y = 0
    for v in word:
        if v < 0:
            mask ^= 1 << ~v
        elif v % 2:
            y += 2-v
        else:
            x += 1-v
        yield mask, x, y


# A gamma pair at each site. Negative indices stand for summed d-dimensional
# photons, 8,9 for e,f and 0..7 for the electron momenta with one mass component.
E, F, LINEAR, MASS = 8, 9, 10, 11


def compress(poly):
    return {key: v for key, v in poly.items() if v}


def sandwiches(w, project_mass):
    """Anticommute the left copy up to its mate. Emit (d degree, sign, word)."""
    if -1 not in w and -2 not in w:
        yield 0, 1, w
        return
    i = w.index(min(w))
    w = w[i:]+w[:i]
    j = w.index(w[0], 1)
    middle, tail = w[1:j], w[j+1:]
    for n, c, u in sandwiches(middle + tail, project_mass):
        yield n+1, (-1)**len(middle)*c, u
    for h, v in enumerate(middle):
        if v == MASS:
            continue
        rest = middle[:h]+middle[h+1:]
        for n, c, u in sandwiches(rest+(v,)+tail, project_mass):
            yield n, 2*(-1)**h*c, u
        # The photon projects out the extra mass coordinate.
        if project_mass and 0 <= v < E:
            for n, c, u in sandwiches(rest+(MASS,)+tail, project_mass):
                yield n, -2*(-1)**h*c, u


@cache
def pfaffian(w):
    """Normalized trace of an even word of unsummed, unexpanded slashes."""
    if not w:
        return {(): 1}
    out = defaultdict(int)
    a = w[0]
    for j in range(1, len(w)):
        b = w[j]
        if a == b and a in (E,F) or max(a,b)==MASS and min(a,b) in (E,F,LINEAR):
            continue
        term = () if min(a,b) >= E or max(a,b)==MASS else ((min(a,b),max(a,b)),)
        for t, c in pfaffian(w[1:j]+w[j+1:]).items():
            out[tuple(sorted(t+term))] += (-1)**(j-1)*c
    return compress(out)


def numerator(word, pol=PLUS, *, project_mass=True):
    w = tuple(z for i,v in enumerate(word) for z in (v if v < 0 else E+pol[v], i))
    out = defaultdict(int)
    for n,c,u in sandwiches(w, project_mass):
        for t,b in pfaffian(u).items():
            out[n,t] += 4*c*b
    pfaffian.cache_clear()
    return compress(out)


def plus(a, b):
    return tuple(sorted(a+b))


@cache
def shifts(p, x, y, q, z, t):
    """Terms of the dot of the two shifted, mass-extended momenta."""
    out = defaultdict(int)
    out[0,0,((min(p,q),max(p,q)),),(),()] = 1
    out[1,0,(),(p,),()] += z
    out[1,0,(),(q,),()] += x
    out[0,1,(),(),(p,)] += t
    out[0,1,(),(),(q,)] += y
    out[1,1,(),(),()] += x*t+y*z
    return compress(out)


def expand(trace, routing):
    """Bidegree, d degree, massive dots and projections on e,f,k,l."""
    @cache
    def product(dots):
        if not dots:
            return {(0,0,(),(),()):1}
        i,j = dots[0]
        out = defaultdict(int)
        for (u,v,ds,ks,ls),c in shifts(*routing[i], *routing[j]).items():
            for (a,b,dt,kt,lt),g in product(dots[1:]).items():
                if a+u <= 2 and b+v <= 2:
                    out[a+u,b+v,plus(ds,dt),plus(ks,kt),plus(ls,lt)] += c*g
        return compress(out)

    out = defaultdict(int)
    for (n,t),c in trace.items():
        e,f = (tuple(sorted(routing[i][0] for i,j in t if j == h)) for h in (E,F))
        for (u,v,ds,ks,ls),g in product(tuple(x for x in t if x[1] < E)).items():
            out[u,v,n,ds,e,f,ks,ls] += c*g
    product.cache_clear()
    return compress(out)


def denominators(routing):
    """(product D)^{-1} * product (1 + shift/D)^{-1} through (2,2)."""
    masks = [p for p,x,y in routing]
    base = tuple(masks.count(i) for i in range(4))
    out = {(0,0,base,(),()): 1}
    for p,x,y in routing:
        terms = compress({(1,0,(p,),()):-2*x, (0,1,(),(p,)):-2*y, (1,1,(),()):-2*x*y})
        if not terms:
            continue
        # The next homogeneous layer in number of shift factors.
        todo = out
        out = defaultdict(int, out)
        while todo:
            layer = defaultdict(int)
            for (a,b,ds,ks,ls),c in todo.items():
                inc = ds[:p]+(ds[p]+1,)+ds[p+1:]
                for (u,v,kt,lt),g in terms.items():
                    if a+u <= 2 and b+v <= 2:
                        key = a+u,b+v,inc,plus(ks,kt),plus(ls,lt)
                        layer[key] += c*g
                        out[key] += c*g
            todo = layer
    result = defaultdict(list)
    for (u,v,ds,ks,ls),c in out.items():
        if c:
            result[u,v].append((ds,ks,ls,c))
    return result


def soft(word, trace, orders=(0,2)):
    """Taylor coefficients (r,r), before angular averaging."""
    routing = tuple(route(word))
    den = denominators(routing)
    out = defaultdict(int)
    for (a,b,n,dots,e,f,ks,ls),c in expand(trace,routing).items():
        for r in orders:
            for powers,kt,lt,g in den[r-a,r-b]:
                key = r,powers,n,dots,e,f,plus(ks,kt),plus(ls,lt)
                out[key] += c*g
    return compress(out)
