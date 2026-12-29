# From slots to all contractions

Take two copies of the symmetric matrix $A$. There are three pairings
of their four slots. One takes a trace of each matrix. The other two
give the same two-edge cycle. What should the library return?

* To expand the three labelled pairings, use multiplicities 1 and 2.
* To divide by diagram symmetries, the denominators are 8 and 4.
* To keep one matrix on each side of a cut, the denominators become 4 and 2.

These are answers to three different questions about the same two diagrams.
[Run the example](../examples/wick.rs) to see all three and then change the
slot character.

```sh
cargo run --locked --example wick
```

```text
Symmetric matrices, 3 pairings, 2 classes
  two traces, labelled 1, marked group 4, full group 8, vanishes false
  two cross-wires, labelled 2, marked group 2, full group 4, vanishes false
Alternating matrices, 3 pairings, 2 classes
  two traces, labelled 1, marked group 4, full group 8, vanishes true
  two cross-wires, labelled 2, marked group 2, full group 4, vanishes false
Four quartic vertices, 2027025 pairings, 20 classes in 3 shared stages
  58 marked classes, 6 placements per unmarked diagram
```

For the alternating matrix, the two-trace graph is still a valid graph.
An odd symmetry kills its coefficient. On the cycle, reversing both
vertices has positive sign. A multiplicity counts pairings irrespective
of sign. In a signed sum you must transport each term with its coefficient.

## Ask for a catalogue

```rust
use canonicalisation::network::{Exchange, SlotGenerator, open::{OpenKind, PortType}};
use canonicalisation::wick::assemble;

let a = OpenKind {
    name: "A".into(),
    slots: vec![PortType::self_dual("V"); 2],
    slot_generators: vec![SlotGenerator { pushforward: vec![1, 0], negative: false }],
    exchange: Exchange::Exchangeable { negative: false },
};
let result = assemble(&[a], &["A", "A"], 0, 100_000)?;
for diagram in result.root().classes() {
    println!("{:?} {}", diagram.piece().network().word(), diagram.labelled());
}
```

The third argument is the desired number of unpaired slots. They have
types but no individual names. To keep the external legs fixed, use the
[open network API](open-networks.md) with a pinned boundary. The fourth
argument limits each canonical search. A limit failure is an error.
An impossible number of free legs gives an empty catalogue.

## Read the history backwards

Each stage describes a product. In the four-vertex example the stages
are $A$, $A^2$ and $A^4$. Both halves use the same catalogue of $A^2$.
The leaves start with all slots open and include every compatible way to
close a pair on a single occurrence. This is how tadpoles enter.

At a split, join two child diagrams by their free legs. The group on each
boundary comes from actual symmetries of that child. A permutation of
the leg types alone need not extend to an allowed symmetry. We keep the
effect on the boundary and the kernel acting inside. Each matching level
is visited once, with its total checked by a [polynomial](open-networks.md#count-before-constructing).

Now forget which occurrence came from which side. Diagrams that coincide
after this step share one entry. Use `stage.split()` to find the two
earlier stages and `diagram.cuts()` to recover each assembly route.

| Field on a cut | Meaning |
|---|---|
| `left`, `right` | Diagram indices in the two child stages |
| `pairs` | Wires between the two child representatives, in leg coordinates |
| `transport` | Move from the glued network to the stored whole diagram |
| `matchings` | Number of boundary matchings represented by this route |
| `stabiliser` | Order of the symmetry group respecting the cut |
| `placements` | Size of this cut's orbit on the whole diagram |
| `labelled` | Number of concrete pairings contributed with the original split fixed |

For four identical quartic vertices, there are $\binom42=6$ ways to mark
the left half. A highly symmetric diagram may have just one orbit of
markings, whereas a diagram with fewer symmetries can have several.
For **each** unmarked diagram, the placement counts add to six. Across the
twenty diagrams we find 58 distinct marked classes.

## Why keep the marked zeros?

Closing another pair can break an odd symmetry of an open object.
Conversely, forgetting a cut can reveal a new odd symmetry.
`diagram.vanishes()` tests for an odd symmetry fixing all surviving legs.
An alternating action on the free legs is retained as boundary data.

The [structured proof](proofs/wick.md) gives inverse cutting and gluing
maps and the double count relating the two group orders. The
[Lean theorems](../lean/Canon/Wick.lean) cover those mathematical
operations. The [tests](../tests/wick.rs) also recover all scalar quartic
graphs, group orders and cut orbits through degree four by an independent
route. This general constructor keeps whole intermediate catalogues.
For large closed quartic products use the [specialised atlas](quartic.md).
