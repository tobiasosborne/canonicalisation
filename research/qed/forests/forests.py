"""Directed rooted words and embedded UV forests. No integral evaluation."""

from collections import Counter
from itertools import combinations
from math import comb, factorial
from typing import NamedTuple


# The nonnegative tokens are fixed photon labels. Negative tokens name
# matched pairs, in order of first appearance after rerooting at photon 0.
def canonical(word):
    i = word.index(0)
    names = {}
    return tuple(x if x >= 0 else names.setdefault(x, -1-len(names))
                 for x in word[i:] + word[:i])


def words(n, k):
    """Grow restricted-growth words, opening each chord exactly once."""
    if n < 4 or n % 2 or k < 0:
        raise ValueError("need even n >= 4 and k >= 0")

    def visit(path, available, opened):
        if not available and opened == k:
            yield path
        for i, x in enumerate(available):
            yield from visit(path + (x,), available[:i] + available[i+1:], opened)
        if opened < k:
            x = -opened - 1
            yield from visit(path + (x,), available + (x,), opened + 1)

    yield from visit((0,), tuple(range(1, n)), 0)


def size(n, k):
    return factorial(n + 2*k - 1) // (2**k * factorial(k))


class Mark(NamedTuple):
    start: int
    width: int  # number of vertices, with all internal chords understood

    @property
    def kind(self):
        return "SV"[self.width % 2] + str(self.width // 2)

    def sites(self, length):
        return tuple((self.start + i) % length for i in range(self.width))


def marks(word):
    """All proper UV intervals, any k. Word assumed valid."""
    length = len(word)
    for i, a in enumerate(word):
        if a >= 0:
            continue
        pending = set()
        for j in range(length):
            b = word[(i+j) % length]
            if b >= 0:
                pending.add(b)
            elif b not in pending:
                pending.add(b)
            else:
                pending.remove(b)
                if len(pending) <= 1:
                    # At each internal cut, some chord must cross the cut.
                    block = [word[(i+h) % length] for h in range(j+1)]
                    if all(set(block[:h]) & set(block[h:]) for h in range(1, j+1)):
                        yield Mark(i, j+1)
            if not pending or len([x for x in pending if x >= 0]) > 1:
                break  # an uncovered cut, or too many fixed legs


def relation(first, second, length):
    a, b = set(first.sites(length)), set(second.sites(length))
    if not a & b:
        return "disjoint"
    if a < b or b < a:
        return "nested"
    return "overlap"


def powerset(items):
    for r in range(len(items)+1):
        yield from combinations(items, r)


def forests(word):
    """Each forest once, including empty. Sorted in directed start order."""
    for family in powerset(tuple(marks(word))):
        if all(relation(a, b, len(word)) != "overlap" for a, b in combinations(family, 2)):
            yield family


def disjoint(word, family):
    return all(relation(a, b, len(word)) == "disjoint" for a, b in combinations(family, 2))


def contract(word, family):
    """Recover a core and (vertex bit, number of following selves) at each site."""
    if not disjoint(word, family) or any(t.width not in (2, 3) for t in family):
        raise ValueError("expected disjoint one-loop marks")
    erased, wrapped = set(), set()
    for t in family:
        i, *middle, j = t.sites(len(word))
        if word[i] >= 0 or word[i] != word[j]:
            raise ValueError("unmatched mark endpoints")
        erased.update([i, j])
        wrapped.update(middle)
    core = [i for i in range(len(word)) if i not in erased]
    # Index zero is always retained, possibly as the middle of a vertex.
    # The unretained endpoints between successive centres also include
    # one outgoing and one incoming wrapper endpoint when present.
    gaps = [((j - i - 1) % len(word) - int(i in wrapped) - int(j in wrapped)) // 2
            for i, j in zip(core, core[1:] + core[:1])]
    return canonical(tuple(word[i] for i in core)), tuple((i in wrapped, g) for i, g in zip(core, gaps))


def rooted(tokens, family):
    pivot = tokens.index(0)
    return canonical(tokens), tuple(sorted(Mark((i-pivot) % len(tokens), w) for i, w in family))


def expand(core, decoration):
    tokens, family = [], []
    fresh = min(core) - 1
    for x, (wrapped, count) in zip(core, decoration, strict=True):
        if wrapped:
            family.append(Mark(len(tokens), 3))
            tokens.extend([fresh, x, fresh])
            fresh -= 1
        else:
            tokens.append(x)
        for _ in range(count):
            family.append(Mark(len(tokens), 2))
            tokens.extend([fresh, fresh])
            fresh -= 1
    return rooted(tokens, family)


def decorations(m, r):
    if not m:
        if not r:
            yield ()
        return
    for d in range(r+1):
        for bit in range(min(d, 1)+1):
            for tail in decorations(m-1, r-d):
                yield ((bool(bit), d-bit),) + tail


def flip(decoration):
    """Switch the first occupied slot. Return the empty decoration unchanged."""
    for i, (vertex, selves) in enumerate(decoration):
        if vertex or selves:
            changed = not vertex, selves + (1 if vertex else -1)
            return decoration[:i] + (changed,) + decoration[i+1:]
    return decoration


def multiplicity(m, r, vertices):
    if not 0 <= vertices <= min(m, r):
        return 0
    return comb(m, vertices) * comb(m + r - vertices - 1, r - vertices)


# Two-loop templates. The cut is at the incoming fermion leg, x is the free
# photon port, child offset and width refer to the uncontracted parent.
TEMPLATES = {
    "abba": ((1, 2),), "abab": ((0, 3), (1, 3)),
    "axbba": ((2, 2),), "abxba": ((1, 3),), "abbxa": ((1, 2),),
    "axbab": ((2, 3),), "abxab": (), "abaxb": ((0, 3),),
}


def parents(core):
    """Independently attach every possible two-loop root and optional child."""
    for i, x in enumerate(core):
        for pattern, children in TEMPLATES.items():
            pos = i if "x" in pattern else i+1
            block = [{"a": -1, "b": -2, "x": x}[s] for s in pattern]
            tokens = list(core[:pos]) + block + list(core[i+1:])
            outer = Mark(pos, len(block))
            yield rooted(tokens, [outer])
            for start, width in children:
                yield rooted(tokens, [outer, Mark(pos+start, width)])


def predicted(n):
    """Occurrences summed over all directed labelled words, k = 2."""
    u = factorial(n)
    one = (n+2) * size(n, 1)
    return Counter({
        "empty": size(n, 2), "S1": one, "V1": one,
        "SS": u*(n+1)//2, "SV": u*n, "VV": u*(n-1)//2,
        "S2": 2*u, "V2": 6*u,
        "S2>S1": u, "S2>V1": 2*u, "V2>S1": 2*u, "V2>V1": 3*u,
    })
