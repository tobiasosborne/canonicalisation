# Large networks by components

The [coset search](coset.md) stores tables for the group on all ports. That is
too much for networks with thousands of tensors. This module finds the connected
components of a flat network, canonicalises each kind of component once, and
combines the results. Analysed pieces can also be joined through their legs
alone. The mathematics is in the [proof](proofs/components.md), and timings are
in the [measurements](measurements/components.md).

```sh
cargo run --example components
```

## Analyse a network

```rust
use canonicalisation::network::components::{Assembly, Catalogue};

let mut catalogue = Catalogue::new();
let mut network = Assembly::new(kinds, Boundary::Free)?;
let a = network.add("F")?;
let b = network.add("F")?;
network.join(Port::new(a, 1), Port::new(b, 0))?;
let analysis = network.analyse(&mut catalogue, 100_000)?;
println!("{} symmetries", analysis.order());
```

`Assembly` stores a flat network. Every slot without a wire has an open leg with
a number that never changes. `Assembly::from_network` copies an
[`OpenNetwork`](open-networks.md). `Analysis` answers these questions.

| Method | Answer |
|---|---|
| `form()` | A complete invariant. Two networks with the same factors are equivalent exactly if their forms are equal |
| `classes()` | The kinds of components and how often each occurs |
| `order()`, `kernel_order()`, `image_order()` | The number of symmetries, of those that fix every leg, and of their effects on the legs |
| `sign()` | `Trivial`, `Alternating` or `Vanishing`, with an odd symmetry |
| `generators()`, `lift(legs)` | Symmetries listed by the points that they move |
| `transport()` | A move to the canonical network |

Orders are kept as products of powers and factorials. The order for a thousand
chains and three scalars is `2^1000 * 3! * 1000!`. `expand()` multiplies it out.

The form is a sorted list of canonical components. It is *not* the least mate
word of the whole network, which the coset search returns. The two agree on which
networks are equivalent, on all orders and on the sign.

Three points need care.

- Factors without slots count. Three equal scalars have six exchanges.
- A network has one sign. If ten factors each allow the move that only changes
  the sign, the order doubles once and not ten times.
- An odd exchange of two *closed* components makes the network zero. An odd
  exchange of two open ones makes it antisymmetric in their legs.

## Change a network

`join` and `cut` edit one wire. The next `analyse` looks only at the components
that were touched. The `Catalogue` remembers every component by its numbering, so
one that was seen before needs no search. A catalogue can be shared by any number
of networks, and it never affects the answer.

`Assembly::glue` joins two networks and marks the factors of each side, as in
[gluing](open-networks.md#joining-two-pieces). `join_marked` marks a single wire.
Symmetries have to preserve marks, and marks stay until you call `forget_marks`.
Three lines between two equal vertices give 6 symmetries with the cut and 12
without it.

## Join analysed parts

An edit inside a large component means a new search of that component. If you
know how the network is built up, use a `Composer`.

```rust
let mut composer = Composer::new();
let left = composer.leaf(left_network, budget)?;
let right = composer.leaf(right_network, budget)?;
let whole = composer.join(&left, &right, &[(0, 1), (3, 2)], budget)?;
println!("{} symmetries that preserve the cut", whole.order());
```

A `Part` knows its group on the legs, with signs, and the order of the subgroup
that fixes them. `join` searches over the legs of both parts and never looks
inside. Equal parts share one class, and a join that was done before is looked up.
After a change to one leaf of a balanced tree, only the joins above it are
repeated.

All cuts of a part are marked. Its symmetries preserve every cut, and parts that
were joined in a different order are different. `expand` writes out the whole
network with marks. Use it to check a result, or call `forget_marks` on it to ask
about the network without cuts. That question needs a full analysis.

## Limits

- The search in one component has no polynomial bound. Regular graphs without
  symmetry need a node for every port, and Cai–Fürer–Immerman graphs need many
  more. `budget` bounds the nodes. If it is exceeded you get an error, and the
  components finished so far are kept.
- A join searches over legs with dense tables, which grow with the square of the
  number of legs. For very small leaves the joins take longer than an analysis
  of the whole network.
- A network has fewer than 2³¹ ports. The size of a part has no such limit.
- An assembly made by `glue` can record about 62 nested cuts. A `Composer` has no
  such limit.

## Evidence

The analysis is Rust code without a proof. Its result can be checked without
trusting it.

```sh
cargo build --locked --example components
(cd lean && lake build canon-check canon-components-check)
target/debug/examples/components input.network 100000 > proof.components
lean/.lake/build/bin/canon-components-check input.network proof.components
python3 tests/components_replay.py target/debug/examples/components lean/.lake/build/bin/canon-check
```

The Rust example reads a problem and writes the evidence. It
prints three lines to stderr: the sign and the number of components and classes,
the number of symmetries, and the number that fix every leg. The Python checker
makes 120 networks, rebuilds the action of every class, sends the coset
certificates to Lean and recomputes the three lines. It also lists all declared
moves of the small networks and rejects damaged evidence. A
[checker in Lean](proofs/component-replay.md) reads the same files.

Parts have no evidence format. They are compared with whole networks in the
tests. To certify a part, expand it and certify the result.

### Problem

Both files consist of tokens separated by spaces or line breaks. All numbers
start at zero.

```text
network-v1 K F L pinned|free
types T  dual[0..T)
kind A distinct|+|- G  type[0..A)          K times
  +|- image[0..A)                          G times after each kind
factors kind[0..F)
marks N  (factor mark) × N
ends N   (port mark) × N
word mate[0..n)
```

The ports of each factor are consecutive, in the order of the factors. A slot
move sends slot `s` to `image[s]`. An entry `n + j` of the word is leg `j`. The
lists of marks are sorted and contain only positive marks.

### Evidence format

```text
components-v1 M C N
move kind L generator[0..L)                M times
class V  kind[0..V) frame[0..V) word[0..E)  B  rank[0..E) if B = 1      C times
  coset-v1 …                               for the word
  coset-v1 …                               with all legs told apart, if the
                                           boundary is free and the class open
component class (factor move) × V          N times
```

A move is a product of generators of its kind, applied from left to right. The
number `G + g` means the inverse of generator `g`. Factors of a class with the
same frame can be exchanged. An entry `E + j` of the word is an open leg of class
`j`. All legs have class zero if the boundary is free. `B` is one exactly if some
wire end of the component has a mark, and the ranks order the marks.

Each `coset-v1` block is a [coset certificate](coset.md) for this action. Its
labels are the `E` ports, the classes of legs, one label for each factor, and the
ranks if `B` is one. Its positions are the ports, twice if `B` is one, and they
carry the word and then the ranks. The generators are the slot moves in the order
of the factors, then the exchanges of neighbours in one frame. Labels move
forward, and positions list where each entry comes from.

A certificate has dense tables for one component, never for the whole network.
Components with a few hundred ports can already be too large for it.
