"""An exact matrix model for all proper forests at N=4, k=1,2.

The matrices test algebraic hypotheses. They are not QED loop integrals.
Take the on-shell scalar projection to be the upper left entry.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from typing import NamedTuple

from forests import canonical, forests, words


class Series(NamedTuple):
    """Truncated scalar power series with coefficients through degree two."""
    a: F
    b: F = F(0)
    c: F = F(0)

    def __add__(x, y):
        return Series(x.a+y.a, x.b+y.b, x.c+y.c)

    def __neg__(x):
        return Series(-x.a, -x.b, -x.c)

    def __sub__(x, y):
        return x + (-y)

    def __mul__(x, y):
        return Series(x.a*y.a, x.a*y.b + x.b*y.a, x.a*y.c + x.b*y.b + x.c*y.a)

    def reciprocal(x):
        return Series(1/x.a, -x.b/x.a**2, x.b**2/x.a**3 - x.c/x.a**2)


class Mat(NamedTuple):
    """2 × 2 matrices over rationals or Series."""
    a: object
    b: object
    c: object
    d: object

    def __add__(x, y):
        return Mat(*(a+b for a, b in zip(x, y)))

    def __sub__(x, y):
        return Mat(*(a-b for a, b in zip(x, y)))

    def scale(x, k):
        return Mat(*(a*k for a in x))

    def __matmul__(x, y):
        return Mat(x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
                   x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d)

    def inverse(x):
        det = x.a*x.d - x.b*x.c
        scale = det.reciprocal() if isinstance(det, Series) else F(1, det)
        return Mat(x.d, -x.b, -x.c, x.a).scale(scale)


I = Mat(1, 0, 0, 1)
ZERO = I.scale(0)
G = Mat(1, 1, 0, -1)  # D(p+q) - D(p) = q G
A, B = Mat(2, 1, 1, -1), Mat(1, 1, 2, 0)
D = Mat(3, 1, -1, 2)
P = D.inverse()
delta = -(A @ P @ B).a
wave = -(A @ P @ G @ P @ B).a
L = I.scale(delta) - D.scale(wave)


def raw_parent(pattern, q=0):
    """Strip the inserted x, then use the same routing on both sides.
    All propagators to its left carry the momentum shift.
    """
    shape = pattern.replace("x", "")
    matrices = {"a": [A, B], "b": [Mat(0, 1, 1, 2), Mat(1, -2, 1, 1)]}
    routing = [D, Mat(2, 1, 1, 4), Mat(1, -1, 3, 2)]
    if shape == "abab":
        routing.reverse()
    value = I
    gap, shifted = -1, True
    for i, t in enumerate(pattern):
        if i:
            inv = routing[gap] + G.scale(q if shifted else 0)
            value = value @ inv.inverse()
        if t == "x":
            value = value @ G
            shifted = False
        else:
            value = value @ matrices[t].pop(0)
            gap += 1
    return value


def children(q):
    """Prepare the open chain explicitly. Keys carry the actual child offset."""
    E = D + G.scale(q)
    Q = E.inverse()
    M = I.scale(delta) - E.scale(wave)
    sigma = {
        ("abba", 1): A @ Q @ M @ Q @ B,
        ("abab", 0): A.scale(wave) @ Q @ B,
        ("abab", 1): A @ Q @ B.scale(wave),
    }
    vertex = {
        ("axbba", 2): A @ Q @ G @ P @ L @ P @ B,
        ("abxba", 1): A @ Q @ G.scale(wave) @ P @ B,
        ("abbxa", 1): A @ Q @ M @ Q @ G @ P @ B,
        ("axbab", 2): A @ Q @ G @ P @ B.scale(wave),
        ("abaxb", 0): A.scale(wave) @ Q @ G @ P @ B,
    }
    return sigma, vertex


def prepare():
    sigma, vertex = children(0)
    assert sum(sigma.values(), ZERO) == (A @ P @ B).scale(wave) + (A @ P @ P @ B).scale(delta)
    for q in (-2, 1, 3):
        shifted, insertions = children(q)
        assert sum(sigma.values(), ZERO) - sum(shifted.values(), ZERO) == sum(
            insertions.values(), ZERO).scale(q)
        assert sum(list(insertions.values())[1:], ZERO) != sum(insertions.values(), ZERO)
    for shape in ("abba", "abab"):
        sigma[shape, None] = raw_parent(shape)
        variants = [shape[:i]+"x"+shape[i:] for i in range(1, 4)]
        for t in variants:
            vertex[t, None] = raw_parent(t)
        for q in (-2, 1, 3):
            assert raw_parent(shape) - raw_parent(shape, q) == sum(
                (raw_parent(t, q) for t in variants), ZERO).scale(q)

    # Project each forest term separately, before summing its parent.
    # A two-point root has a local constant and a slope. Each slope is
    # minus the projected sum of its photon insertions at q = 0.
    derivatives = {
        ("abba", 1): [("axbba", 2), ("abxba", 1), ("abbxa", 1)],
        ("abab", 0): [("abaxb", 0)], ("abab", 1): [("axbab", 2)],
    }
    for t in ("abba", "abab"):
        derivatives[t, None] = [(t[:i]+"x"+t[i:], None) for i in range(1, 4)]
    roots = {key: (-value.a, -sum(vertex[j].a for j in derivatives[key]))
             for key, value in sigma.items()}
    roots.update({key: (None, -value.a) for key, value in vertex.items()})
    sigma2 = raw_parent("abba") + raw_parent("abab")
    tau = -sigma2.a - delta * (A @ P @ P @ B).a
    assert sum(roots[key][0] for key in sigma) == tau + wave*delta
    assert sum(roots[key][1] for key in sigma) == sum(roots[key][1] for key in vertex)
    roots["aa", None] = (delta, wave)
    roots["axa", None] = (None, wave)
    return roots, tau


@cache
def factors(core):
    """One deterministic routing per rooted core, independent of the decorations."""
    return tuple((Mat(1+x, 2, -1, 1), Mat(3+i, 1+x, -1, 2+i))
                 for i, x in enumerate(core))


def maximal_marks(family):
    outer = max(family, key=lambda t: t.width, default=None)
    return (outer,) if outer and outer.width > 3 else family


def local_key(word, outer, family):
    """External port x includes a chord leaving the interval."""
    block = [word[i] for i in outer.sites(len(word))]
    names = {}
    pattern = []
    for t in block:
        if block.count(t) == 1:
            pattern.append("x")
        else:
            if t not in names:
                names[t] = "ab"[len(names)]
            pattern.append(names[t])
    child = None
    if outer.width > 3 and len(family) == 2:
        inner, = (f for f in family if f != outer)
        child = (inner.start-outer.start) % len(word)
    return "".join(pattern), child


def classes(roots):
    """Replay the batch partition against every original occurrence ID."""
    inventory = [(word, f, t) for word in words(4, 2) for f in forests(word)
                 for t in maximal_marks(f)]
    groups = defaultdict(list)
    for i, (word, family, t) in enumerate(inventory):
        groups[local_key(word, t, family)].append(i)

    def verify(batches):
        if set(batches) != set(roots):
            return False
        if sorted(i for group in batches.values() for i in group) != list(range(len(inventory))):
            return False
        for key, group in batches.items():
            for i in group:
                word, family, t = inventory[i]
                if key != local_key(word, t, family):
                    return False
        return True

    assert len(inventory) == 1488 and len(groups) == 18 and verify(groups)
    assert len(groups["aa", None]) == 576 and len(groups["axa", None]) == 528
    assert all(len(group) == 24 for (t, _), group in groups.items() if len(t) > 3)
    # A repeated ID, then a different embedding of the same unmarked parent.
    wrong = {key: group.copy() for key, group in groups.items()}
    row = wrong["aa", None]
    row[1] = row[0]
    assert not verify(wrong)
    a, b = groups["abab", 0], groups["abab", 1]
    a[0], b[0] = b[0], a[0]
    assert not verify(groups)
    print("Replayed 1488 attachments in 18 classes, rejected duplicate and swapped child")


def evaluate(word, family, roots):
    """Replace maximal intervals by their projected local operators.
    Multiply the actual P L P chains. No use of the transfer polynomial.
    """
    erased, wrappers, gaps = set(), {}, {}
    for mark in maximal_marks(family):
        sites = mark.sites(len(word))
        erased.update(sites)
        constant, slope = roots[local_key(word, mark, family)]
        if mark.width % 2:
            centre = sites[1] if mark.width == 3 else next(i for i in sites if word[i] >= 0)
            erased.remove(centre)
            wrappers[centre] = slope
        else:
            gaps[sites[0]] = constant, slope
    indices = [i for i in range(len(word)) if i not in erased]
    core = canonical(tuple(word[i] for i in indices))
    value = I
    for (v, inv), i, j in zip(factors(core), indices, indices[1:] + [len(word)], strict=True):
        prop = inv.inverse()
        value = value @ v.scale(wrappers.get(i, 1)) @ prop
        for start in range(i+1, j):
            if start in gaps:
                constant, slope = gaps[start]
                value = value @ (I.scale(constant) - inv.scale(slope)) @ prop
    return core, value


def shifted(core, tau):
    """Independently substitute D -> D - t δ - t² τ in the matrix inverse."""
    value = Mat(*(Series(F(z)) for z in I))
    for v, inv in factors(core):
        vertex = Mat(*(Series(F(z)) for z in v))
        shifted_inv = Mat(*(Series(F(z), -unit*delta, -unit*tau) for z, unit in zip(inv, I)))
        value = value @ vertex @ shifted_inv.inverse()
    return tuple(Mat(*(entry[i] for entry in value)) for i in range(3))


def replay(k, roots, tau):
    sums = defaultdict(lambda: ZERO)
    counts = Counter()
    for word in words(4, k):
        for family in forests(word):
            core, value = evaluate(word, family, roots)
            sums[core] += value
            counts[core] += 1
    for r in range(k+1):
        for core in words(4, k-r):
            assert sums.pop(core) == shifted(core, tau)[r]
    assert not sums
    print(f"k={k} all {counts.total()} forest terms agree per core with inverse-matrix mass substitution")
    return counts


def adversaries(roots, tau):
    core = (0, 1, 2, 3)
    # Dropping the mixed term changes the divided derivative at order two.
    good = shifted(core, tau)
    bad = shifted(core, tau - wave*delta)
    assert good[2] - bad[2] == good[1].scale(wave) != ZERO
    # Equal scalar denominators can hide different ordered numerators.
    # G²=1 and det(3 I ± G)=8, but the projected inverses differ.
    assert G @ G == I
    plus, minus = I.scale(3)+G, I.scale(3)-G
    assert plus @ minus == I.scale(8)
    assert plus.inverse().a != minus.inverse().a
    # Corrupt an actual nested child. The per-core replay must fail.
    bad_roots = dict(roots)
    bad_roots["abba", 1] = (F(0), F(0))
    try:
        replay(2, bad_roots, tau)
    except AssertionError:
        pass
    else:
        raise AssertionError("accepted a missing nested contribution")
    print("Rejected missing mixed and nested terms, distinguished equal denominators")


if __name__ == "__main__":
    roots, tau = prepare()
    print(f"Toy on-shell data δ={delta}, w={wave}, τ={tau}")
    classes(roots)
    for k in (1, 2):
        replay(k, roots, tau)
    adversaries(roots, tau)
