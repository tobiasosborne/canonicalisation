# Open networks and gluing

An open network is a piece of a tensor network or diagram with numbered legs.
Each slot has a type, and a leg takes the type of its slot. This guide covers
the symmetries of one piece, the ways to join two pieces, and what is lost or
gained when the cut between them is forgotten. The mathematics is in the
[proof](proofs/open.md).

```sh
cargo run --example gluing
```

## Symmetries of one piece

Build an `OpenNetwork` from `OpenKind`s, factor names and wires, as for a
[closed network](networks.md). Wires must join dual types. Slot generators must
preserve types. Then choose which leg moves to allow.

| Boundary | Allowed moves of the legs |
|---|---|
| `Boundary::Pinned` | None |
| `Boundary::Free` | Exchanges of legs with the same type, with positive sign |

`analyse(boundary, budget)` returns the canonical network, a move that reaches
it, and the symmetry group. A `Move` records four things: the permutation of
the factors, of the ports and of the legs, and the sign. The factors are listed
because a factor without slots leaves no trace in the wiring. Three identical
scalar factors have six exchanges, and all six are kept.

The symmetry group $H$ acts on the legs. `BoundaryGroup` separates its image
$A$ from its kernel $K$, the symmetries that fix every leg.

- `image_order()`, `kernel_order()` and `order()` satisfy $|H|=|A||K|$.
- `lift(&legs)` returns a symmetry with the given effect on the legs, if there
  is one. The other lifts differ from it by elements of $K$.
- `sign()` has three cases.

| `BoundarySign` | Meaning |
|---|---|
| `Trivial` | Every symmetry is positive |
| `Alternating(g)` | `g` is odd, and every odd symmetry moves a leg. The piece is antisymmetric. It is not zero |
| `Vanishing(k)` | `k` is odd and fixes every leg. The piece is zero |

An antisymmetric tensor with open legs is in the second case. Whether it
cancels depends on what it is joined to.

For two pieces with the same canonical form, `transports_to` returns every move
from one to the other as a coset of the symmetry group.

## Joining two pieces

A gluing is a list of pairs (left leg, right leg) with dual types. The other
legs stay open. `glue(&left, &right, &pairs, budget)` finds the canonical pairs
under the symmetries of both pieces, and the symmetries of the result that
preserve the cut and its two sides. If every leg is joined, the classes are the
double cosets $A\backslash F/B$ of the two boundary groups.

The search sees only the legs. Its result is lifted to the pieces, and both
kernels are added. A factor deep inside one piece therefore costs nothing
during the search, and its symmetries still appear in the answer.

`classify_gluings(&left, &right, legs, budget)` lists one gluing for every
class. It checks that the class sizes add up to the number of typed matchings.
In the example, four antisymmetric and four symmetric two-index tensors have
$8!=40320$ complete gluings in five classes. Three classes vanish.

## Forgetting the cut

The marked group is a subgroup of the symmetries of the glued network. For two
vertices joined by three lines, exchanging the vertices is a symmetry of the
graph, but it exchanges the sides of the cut. Two different marked classes can
also give the same graph.

`piece().forget_cut(budget)` analyses the result again with all its
symmetries. `GluingClasses::forget_cuts` groups the marked classes by graph and
counts the cuts of each graph. For closed graphs, `signed_sum` gives the signed
number of labelled gluings. A class can survive with its cut marked and still
vanish as a graph, because an odd symmetry exchanges the sides.

## What is proved, checked and tested

**Proved in Lean**, for every input to the [theorems](proofs/open.md#lean-statements).
The structure of $H$, the order and generators of the marked group, double
cosets, elimination of leg names, preservation of a cut, and completeness of a
list whose class sizes add up.

**Checked in Lean for one input.** An accepted [coset certificate](proofs/coset-replay.md)
for an exported action gives the exact order of the symmetry group, detects an
odd symmetry, and gives the size of the class. Three exports are available.

| Export | Certified stabiliser | Sign `0` means |
|---|---|---|
| `compile(Boundary::Free)` | $H$ | Some symmetry is odd |
| `compile(Boundary::Pinned)` | $K$ | The piece is zero |
| `compile_gluing(…)` | Marked group | Some marked symmetry is odd |

The first and third rows need care. Sign `0` can come from an odd symmetry
that moves open legs, and then the network is not zero.

**Tested.** The Rust code that builds the layout, lifts symmetries and
enumerates classes is compared with direct enumeration in
[tests/open.rs](../tests/open.rs). [tests/open_replay.py](../tests/open_replay.py)
sends the example's pieces and classes through the Rust certificate producer
and the Lean checker, and compares orders, signs and class sizes.

```sh
cargo test --locked --test open
cargo build --locked --bins --example gluing
(cd lean && lake build)
python3 tests/open_replay.py target/debug/examples/gluing \
    target/debug/canon-coset lean/.lake/build/bin/canon-check
```

## Limits

- Leg exchanges have positive sign. Include any other convention in the sign
  attached to the use of a leg order.
- The two sides are distinguished. If both pieces are the same, exchanging them
  is found only after forgetting the cut.
- Two legs of one piece cannot be joined to each other by `glue`. Join them when
  building the piece.
- `classify_gluings` adds one pair at a time and can hold many intermediate
  classes. The budget applies to each canonical search, not to the number of
  classes.
- `signed_sum` treats closed graphs with unit weights.
