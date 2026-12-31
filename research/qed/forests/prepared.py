"""An independent all-depth test with exact ordered 2 × 2 integer matrices.

For each open forest, recursively project its proper children. Compare
the resulting sums to the bare cores with shifted mass and one surplus Z.
"""

from counts import lines, root
from operators import A, I, ZERO, Mat

G = Mat(0, 1, 0, 0)
B = Mat(2, 1, 1, 2)
D = [I+G, I+G.scale(2)]
P = [I-G, I-G.scale(2)]
assert all(d @ p == p @ d == I for d, p in zip(D, P))


def restrict(edges, i, j):
    return tuple((a-i, b-i) for a, b in edges if i <= a < b <= j)


def chain(n, pairs, family, projections):
    """Emit atoms with their external port and projected coefficients.
    A two-point root is one local matrix between two propagators.
    """
    vertices = [G]*n
    for i, j in pairs:
        vertices[i], vertices[j] = A, B
    # Nested intervals may share a start. Only maximal roots act here.
    start = {}
    for i, j in family:
        start[i] = max(start.get(i, j), j)
    i = 0
    while i < n:
        if i not in start:
            yield vertices[i], None, 1
            i += 1
            continue
        j = start[i]
        inside = restrict(pairs, i, j)
        children = restrict(tuple(t for t in family if t != (i, j)), i, j)
        mass, slope = projections[j-i+1, inside, children]
        ports = set(range(j-i+1)).difference(k for edge in inside for k in edge)
        assert len(ports) == (mass is None)
        yield vertices[i+ports.pop()] if ports else None, mass, slope
        i = j+1


def explicit(atoms, p):
    """Multiply ordered factors and differentiate a self-energy in p.
    In a vertex the insertion G separates momentum p on the left from 0
    on the right. Only the value, not its derivative, is used there.
    """
    value, slope = I, ZERO
    for index, (vertex, mass, w) in enumerate(atoms):
        if index:
            slope, value = slope @ P[p] - value @ P[p] @ G @ P[p], value @ P[p]
        if vertex is None:
            factor = I.scale(mass) - D[p].scale(w)
            slope = slope @ factor - value @ G.scale(w)
        else:
            factor = vertex.scale(w)
            slope = slope @ factor
            if vertex == G:
                p = 0
        value = value @ factor
    return value, slope


def shifted_bare(vertices, p, degree, delta, z):
    """Coefficient of Z times the bare word with P replaced by (D-Δ)⁻¹."""
    def shifted_line(idx):
        result = [P[idx]]
        for r in range(1, degree+1):
            result.append(P[idx] @ sum((result[r-i].scale(delta[i])
                                        for i in range(1, r+1)), ZERO))
        return result

    props = [shifted_line(i) for i in range(2)]
    result = [I.scale(z[j]) for j in range(degree+1)]
    for index, vertex in enumerate(vertices):
        if index:
            result = [sum((result[r-i] @ props[p][i] for i in range(r+1)), ZERO)
                      for r in range(degree+1)]
        result = [v @ vertex for v in result]
        if vertex == G:
            p = 0
    return result[degree]


def check(limit):
    projections = {}
    delta, z = [0], [1]
    bare = [[], []]
    for h in range(1, limit+1):
        values = [[ZERO, ZERO], [ZERO, ZERO]]
        derivative = ZERO
        for free in (0, 1):
            n = 2*h+free
            for pairs, family in lines(h, free):
                atoms = tuple(chain(n, pairs, family, projections))
                if not family:
                    bare[free].append((h, [v for v, _, _ in atoms]))
                v0, slope = explicit(atoms, 0)
                v1, _ = explicit(atoms, 1)
                values[free][0] += v0
                values[free][1] += v1
                if not free:
                    derivative += slope
                key = n, pairs, family
                assert key not in projections
                projections[key] = (None, -v0.a) if free else (-v0.a, slope.a)

            for p in (0, 1):
                expected = sum((shifted_bare(word, p, h-j, delta, z)
                                for j, word in bare[free]), ZERO)
                assert expected == values[free][p], (h, free, p)

        sigma, vertex = values
        assert sigma[0] - sigma[1] == vertex[1]
        assert derivative + vertex[0] == ZERO
        z.append(derivative.a)
        delta.append(-sigma[0].a - sum(z[i]*delta[h-i] for i in range(1, h)))
        assert all(delta[1:]) and all(z[1:])
        count = root(h, 0).total() + root(h, 1).total()
        print(f"h={h} {count} open forests, both Ward tests and surplus Z, toy w={z[h]} Δ={delta[h]}")
    assert len(projections) == sum(root(h, e).total() for h in range(1, limit+1) for e in (0, 1))


if __name__ == "__main__":
    check(4)
