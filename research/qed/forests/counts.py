"""Count forests by number of marks without forming a labelled word."""

from collections import Counter
from functools import cache
from itertools import combinations
from math import prod

from forests import forests, size, words


@cache
def irreducible(h):
    """Matchings with no closed proper prefix. Subtract by first such cut."""
    def all_pairs(n):
        return prod(range(1, 2*n, 2))
    return all_pairs(h) - sum(irreducible(i)*all_pairs(h-i) for i in range(1, h))


def add_product(result, a, b):
    for i, x in a.items():
        for j, y in b.items():
            result[i+j] += x*y


@cache
def root(h, free):
    """Open path, including the selected parent. Keys count selected nodes."""
    result = Counter()
    for j in range(1, h+1):
        bare = irreducible(j) * (2*j-1 if free else 1)
        sites = 2*j + free
        for marks, count in decorate(sites, sites-1, h-j).items():
            result[marks+1] += bare*count
    return result


@cache
def decorate(sites, gaps, order):
    """Choose zero or one vertex per site and an ordered sequence per gap."""
    if not order:
        return Counter({0: 1})
    if not sites and not gaps:
        return Counter()
    if sites:
        result = decorate(sites-1, gaps, order).copy()
        for h in range(1, order+1):
            add_product(result, root(h, 1), decorate(sites-1, gaps, order-h))
    else:
        result = decorate(0, gaps-1, order).copy()
        for h in range(1, order+1):
            add_product(result, root(h, 0), decorate(0, gaps, order-h))
    return result


def census(n, k):
    result = Counter()
    for j in range(k+1):
        m = n+2*j
        for marks, count in decorate(m, m, k-j).items():
            result[marks] += size(n, j)*count
    return result


# Independent small open-line test. Pair the leftmost unused position.
# Derive embedded children by scanning every proper linear subinterval.
def pairings(indices):
    if not indices:
        yield ()
        return
    for j in indices[1:]:
        for rest in pairings(tuple(i for i in indices[1:] if i != j)):
            yield ((indices[0], j),) + rest


def uv(pairs, first, last):
    inside = [(i, j) for i, j in pairs if first <= i < j <= last]
    return (last-first+1 - 2*len(inside) <= 1 and
            all(any(i <= p < j for i, j in inside) for p in range(first, last)))


def compatible(a, b):
    i, j = a
    k, l = b
    return j < k or l < i or i <= k <= l <= j or k <= i <= j <= l


def lines(h, free):
    """Emit a bare matching and every compatible proper forest on it."""
    sites = range(2*h+free)
    for skip in sites if free else (None,):
        for pairs in pairings(tuple(i for i in sites if i != skip)):
            if not uv(pairs, 0, sites[-1]):
                continue
            candidates = [(i, j) for i, j in combinations(sites, 2)
                          if (i, j) != (0, sites[-1]) and uv(pairs, i, j)]
            for r in range(len(candidates)+1):
                for family in combinations(candidates, r):
                    if all(compatible(a, b) for a, b in combinations(family, 2)):
                        yield pairs, family


def explicit_root(h, free):
    return Counter(1+len(family) for _, family in lines(h, free))


def avoided(n):
    w0, w1 = size(n, 0), size(n, 1)
    proper = census(n, 2).total() - size(n, 2)
    positions = (n+2)*w1 + (n+n*(n+1)//2)*w0
    derivatives = w1+2*w0
    assert proper == (n*n + 5*n + 18) * n * w0
    unit = 1 if n < 10 else w0
    assert all(v % unit == 0 for v in (proper, positions, derivatives))
    scale = "" if unit == 1 else f" (units of {n-1}!)"
    print(f"N={n}{scale} {proper//unit} nonempty forests -> "
          f"{positions//unit} mass placements -> {derivatives//unit} derivatives")


if __name__ == "__main__":
    for h in range(1, 5):
        for free in (0, 1):
            assert explicit_root(h, free) == root(h, free)
        print(f"h={h} open forests S={dict(root(h, 0))} V={dict(root(h, 1))}")
    for k in range(4):
        actual = Counter(len(f) for word in words(4, k) for f in forests(word))
        assert census(4, k) == actual
        print(f"N=4 k={k} all forests by size {dict(sorted(actual.items()))}")
    for n in (4, 6, 100):
        avoided(n)
