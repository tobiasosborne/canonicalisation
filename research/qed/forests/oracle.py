"""Cross-check a cut scan, edge-subset search and inverse insertion on labelled circles."""

from collections import Counter
from itertools import combinations, permutations
from math import factorial

from forests import (
    Mark, canonical, contract, decorations, disjoint, expand, flip, forests,
    marks, multiplicity, parents, predicted, relation, size, words,
)


def edge_forests(word):
    """No interval or chord-template logic. Edge identities distinguish parallel edges."""
    length = len(word)
    edges = [(i, (i+1) % length) for i in range(length)]
    edges += [(i, j) for i, j in combinations(range(length), 2) if word[i] == word[j]]
    endpoints = [(1 << i) | (1 << j) for i, j in edges]

    def spans(mask, vertices):
        component = vertices & -vertices
        while True:
            old = component
            work = mask
            while work:
                edge = work & -work
                work -= edge
                pair = endpoints[edge.bit_length()-1]
                if pair & component:
                    component |= pair
            if component == vertices or component == old:
                return component == vertices

    uv = {}
    for mask in range(1, (1 << len(edges)) - 1):
        vertices = 0
        work = mask
        while work:
            edge = work & -work
            work -= edge
            vertices |= endpoints[edge.bit_length()-1]
        # Independent degree count using loop rank and internal line types.
        loops = mask.bit_count() - vertices.bit_count() + 1
        photons = (mask >> length).bit_count()
        if loops < 1 or 4*loops - mask.bit_count() - photons < 0:
            continue
        if all(spans(mask ^ (1 << i), vertices)
               for i in range(len(edges)) if (mask >> i) & 1):
            uv[mask] = vertices

    def compatible(a, b):
        return not uv[a] & uv[b] or (a & b) in (a, b)

    answer = set()
    for r in range(len(uv)+1):
        for family in combinations(uv, r):
            if all(compatible(a, b) for a, b in combinations(family, 2)):
                answer.add(frozenset(family))
    return answer


def edge_encoding(word, family):
    """Convert enumerated intervals to the oracle's edge IDs."""
    chords = [(i, j) for i, j in combinations(range(len(word)), 2) if word[i] == word[j]]
    masks = set()
    for t in family:
        vertices = t.sites(len(word))
        mask = sum(1 << i for i in vertices[:-1])
        mask += sum(1 << (len(word)+k) for k, (i, j) in enumerate(chords)
                    if i in vertices and j in vertices)
        masks.add(mask)
    assert len(masks) == len(family)
    return frozenset(masks)


def independent_words(n, k):
    """Assign labels to free positions after choosing the pairs explicitly."""
    def match(indices, count):
        if not count:
            yield (), indices
            return
        i = indices[0]
        for j in indices[1:]:
            rest = tuple(v for v in indices if v not in (i, j))
            for pairs, single in match(rest, count-1):
                yield ((i, j),) + pairs, single
        if len(indices) > count*2:
            for pairs, single in match(indices[1:], count):
                yield pairs, (i,) + single

    for pairs, single in match(tuple(range(1, n+2*k)), k):
        row = [0] * (n+2*k)
        for c, (i, j) in enumerate(pairs, 1):
            row[i] = row[j] = -c
        for labels in permutations(range(1, n)):
            for i, x in zip(single, labels):
                row[i] = x
            yield tuple(row)


def edges():
    for k in range(3):
        catalogue = set(words(4, k))
        count = 0
        for word in independent_words(4, k):
            catalogue.remove(word)
            count += 1
            by_lines = edge_forests(word)
            by_paths = [edge_encoding(word, f) for f in forests(word)]
            assert set(by_paths) == by_lines and len(by_paths) == len(by_lines), word
        assert not catalogue and count == size(4, k)
        print(f"N=4 k={k} all {count} words and {count * (2**(4+3*k)-2)} proper nonempty edge subsets")


def classify(word, family):
    if not family:
        return "empty"
    if len(family) == 1:
        return family[0].kind
    a, b = family
    if relation(a, b, len(word)) == "nested":
        return ">".join(t.kind for t in sorted(family, key=lambda x: -x.width))
    assert disjoint(word, family) and max(a.width, b.width) <= 3
    return "".join(sorted((a.kind[0], b.kind[0])))


def two(n):
    census = Counter()
    attached = Counter(item for core in words(n, 0) for item in parents(core))
    assert all(v == 1 for v in attached.values())
    overlaps = 0
    for word in words(n, 2):
        for a, b in combinations(marks(word), 2):
            if relation(a, b, len(word)) == "overlap":
                assert a.kind == b.kind == "V1"
                overlaps += 1
        for family in forests(word):
            key = classify(word, family)
            census[key] += 1
            if "2" in key:
                assert attached.pop((word, family)) == 1
    assert not attached and census == predicted(n) and overlaps == factorial(n)
    print(f"N={n} k=2 {dict(sorted(census.items()))}, {overlaps} excluded overlaps")


def disjoint_test(n, k):
    """Two-sided checks plus cardinalities avoid storing all marked words."""
    by_core = Counter()
    for word in words(n, k):
        for f in forests(word):
            if disjoint(word, f) and all(t.width <= 3 for t in f):
                core, dec = contract(word, f)
                assert expand(core, dec) == (word, f)
                by_core[core, len(f), sum(v for v, _ in dec)] += 1
    total = sum(by_core.values())
    for r in range(k+1):
        m = n+2*(k-r)
        decs = list(decorations(m, r))
        assert len(decs) == len(set(decs))
        for d in decs:
            e = flip(d)
            assert flip(e) == d and sum(v+s for v, s in e) == r
            if r:
                assert sum(s+t for (_, s), (_, t) in zip(d, e)) % 2 == 1
        for core in words(n, k-r):
            for vertices in range(r+1):
                assert by_core.pop((core, r, vertices), 0) == multiplicity(m, r, vertices)
            for d in decs:
                word, family = expand(core, d)
                assert contract(word, family) == (core, d)
                assert set(family) <= set(marks(word)) and disjoint(word, family)
    assert not by_core
    print(f"N={n} k={k} {total} disjoint marked words, both inverses and parity")


def adversaries():
    # An unmarked chord skeleton cannot even determine the available subtractions.
    tight = (0, 1, 2, 3, -1, -2, -1, -2)
    spread = (0, -1, 1, -2, 2, -1, 3, -2)
    assert [x for x in tight if x < 0] == [x for x in spread if x < 0]
    assert len(list(forests(tight))) == 6 and list(forests(spread)) == [()]
    assert canonical(tight[::-1]) != tight
    # The same denominator data of the uncontracted graph supports two
    # overlapping embeddings. Their free ports and insertion sites differ.
    left, right = (Mark(4, 3),), (Mark(5, 3),)
    assert contract(tight, left) != contract(tight, right)
    assert left + right not in forests(tight)
    assert edge_encoding(tight, left + right) not in edge_forests(tight)
    # Check wrapping photon 0 and two consecutive selves across the root cut.
    core = (0, 1, 2, 3)
    d = ((True, 0), (False, 0), (False, 0), (False, 2))
    w, f = expand(core, d)
    assert contract(w, f) == (core, d)
    assert Mark(len(w)-1, 3) in f
    # A chain of depth three is outside the disjoint count.
    deep = (0, 1, 2, 3, -1, -2, -3, -3, -2, -1)
    assert (Mark(4, 6), Mark(5, 4), Mark(6, 2)) in forests(deep)
    assert edge_forests(deep) == {edge_encoding(deep, f) for f in forests(deep)}
    print("Checked root, reflection, chord erasure, overlap, repeated gap and deep nesting")


if __name__ == "__main__":
    edges()
    for photons in (4, 6):
        two(photons)
    for chords in (2, 3):
        disjoint_test(4, chords)
    adversaries()
