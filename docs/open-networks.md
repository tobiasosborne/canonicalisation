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

## Count before constructing

Use `network::glue::count_gluings` on the two lists of leg types alone.
`Legs::All` exhausts **both** boundaries. `Legs::Exactly(3)` can leave
unused legs on either side. The right types are dualised by the function.

With three left and four right legs of a single self-dual type,
`counts_by_size` returns $[1,12,36,24]$. At size two, choose two of the
three left legs and give them distinct partners in $4\cdot3$ ways.
For several types multiply these polynomials. A request for just one
coefficient retains only the degrees that can still contribute to it.
The [proof](proofs/open.md#a-polynomial-instead-of-a-branching-tree)
connects this algorithm to the definition of a matching.

For all possible internal contractions of an entire product, including
loops, use [Wick assembly](wick.md). It shares the search across sizes.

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

For quartic vertices, [one gluing read three ways](glued.md) replays the
full, marked and boundary groups of a closed diagram from the caller's
slots. A [second checker](proofs/flag-incidence.md) recovers the same
groups from graph coverage proofs.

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
    target/debug/canon-coset lean/.lake/build/bin/canon-check \
    lean/.lake/build/bin/canon-gluing-check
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

## Replay an entire class list

```sh
make open-check
mkdir -p target/gluing
target/debug/examples/gluing target/gluing
lean/.lake/build/bin/canon-gluing-check target/gluing/mixed.glue target/gluing/mixed.classes
```

The mixed example has two upper legs and one lower leg on the first piece,
with opposite variances on the second. Join two pairs. The six labelled
matchings fall into classes of sizes two and four. The checker reports
`verified 2 classes covering 6 typed gluings`. Omitting either class
fails. For the scalar example, replacing one class of size six with
another copy of the other class of size six fails even though the total
still equals 36.

Rust [`network::glue::replay`](../src/network/glue/replay.rs) provides
`write_interface` for the caller's problem, and `certify` followed by
`Certificate::write` for the proposed classes. To verify a result, keep
the problem under the caller's control. The checker proves coverage
relative to these two boundary groups, including their specified hidden
actions. Establishing that they are the intended symmetries of the
original pieces is a separate task.

The two files use whitespace-separated tokens and zero-based indices.
Square brackets indicate repetition. First supply the interface.

```text
gluing-v1 l r h d k
colours [l left colours] [r dualised right colours]
numbering [l+r images]
first u [u signed moves of dimensions l h]
second v [v signed moves of dimensions r d]
```

The boundaries have $l,r$ legs and $h,d$ hidden points. Join exactly $k$
pairs. Matching colours must agree. Numbering maps the concatenated
legs (first side, then second) to positions in a mate word. In each
signed move give the sign, the pullback of the legs and the pushforward
of the hidden points. Rust lists occurrences followed by ports.

The second file starts with `classes-v1 c` and contains $c$ records.

```text
matching [l right partners] [r left partners]
coset-v1 [contents of one compact coset certificate]
```

An unmatched leg has right partner $r$ or left partner $l$, respectively.
Both tables must agree. The checker constructs each mate word and
generator list from this matching and the same interface. The
[acceptance theorem](proofs/open.md#checking-a-whole-list) proves that
the accepted representatives are inequivalent and exhaustive. It
also gives the signed coset results for each. Lean independently computes the typed count with packed coefficient
tables. An empty list passes precisely when the
types and requested size permit no matches, provided both groups
preserve the declared colours.
