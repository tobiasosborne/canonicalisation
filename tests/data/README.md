# Glued quartic reference

Run the standalone oracle from the repository root to regenerate or compare
[the fixture](quartic_reference.json).

```sh
python3 tests/quartic_reference.py
diff -u tests/data/quartic_reference.json <(python3 tests/quartic_reference.py)
```

Flags `0` through `3` belong to vertex 0, and flags `4` through `7` to
vertex 1. Each flag has the same self-dual type. A mate word gives the
partner of each flag in this order. A permutation lists the new position
of each old flag. The scalar representative is the least mate word in
its orbit in lexicographic order.

The cut makes vertex 0 the left child and vertex 1 the right child. In a
child, each incident cross-edge end becomes a free flag. The boundary
image acts on the free flags and the kernel fixes all of them pointwise.
The `gluing` object uses local mate indices and `null` for free flags.
It lists the right free-leg index for each left free leg. Free legs are
numbered in increasing local flag order on each child.
The labelled gluing count holds the child matchings fixed and varies the
bijection between their free flags. The labelled pairing count also
varies the internal child matchings. After restoring scalar vertex
exchange, the two choices of left vertex form one orbit of cuts.

| Cross edges | Labelled gluings per fixed children | Labelled pairings | Scalar marked order | Scalar full order | Curvature dimension |
|---:|---:|---:|---:|---:|---:|
| 4 | 24 | 24 | 24 | 48 | 1 |
| 2 | 2 | 72 | 8 | 16 | 1 |
| 0 | 1 | 9 | 64 | 128 | 1 |

With two alternating vertices and positive vertex exchange, a flag move
has the product of the two slot signs. On four cross edges they agree,
so all stabilisers have positive sign. For the alternating vertex-exchange
reading, both slot actions are trivial and exchanging the two vertices
has negative sign, which forces zero for all three fixtures.

For the mixed reading, vertex 0 carries the parity character on its four
slots, and vertex 1 carries the trivial character. The two vertex kinds
are distinct. Forgetting the cut therefore keeps the vertex order fixed.
An odd witness fixes the mate word and makes the contraction zero over
the rationals. With four cross edges the left child's boundary kernel is
trivial. The odd witness exchanges two of the cross edges in the glued
graph. With internal loops, flipping a loop on the left already gives
an odd boundary kernel element.

The curvature reading uses two identical commuting algebraic curvature
tensors in stable dimension. The columns are all raw mate words of the
specified topology. Relations are the two local pair antisymmetries,
pair exchange, factor exchange and the local identity
`abcd + acdb + adbc = 0`. Row reduction over the rationals selects the
free columns with the largest available column used as pivot. The four-edge
square spans its one-dimensional quotient. The crossed sample reads the
right slots as `acdb` and equals `-1/2` times the square in this basis.
For comparison with the ordinary solver, the four binary mask words are
also expressed in primitive integer coordinates on the line. Bit `v`
reads the slots at vertex `v` as `acdb`. The first mask with odd coordinate
gives the ordinary basis element, and the fixture lists the representative's
coordinate in that basis. With four cross edges it is `-2` in mask `[1]`.
