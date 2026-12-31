# Reuse an answer in the next calculation

Take an antisymmetric tensor $A_{ij}$ with two open legs. Exchanging the legs
changes its sign. Attach a symmetric $S^{ij}$ and the contraction vanishes.
Attach an antisymmetric $B^{ij}$ and the two signs cancel, so it can survive.
A normal form of $A$ alone cannot tell these cases apart. **The symmetry has to
travel with the representative.**

Every solver below can return its result as a [`Canon`](../src/answer.rs). It
holds what the next step needs and says how far each part has been checked.

```rust
use canonicalisation::Sign;
use canonicalisation::answer::{Outcome, open};
use canonicalisation::group::Permutation;
use canonicalisation::network::boundary::BoundarySign;
use canonicalisation::network::glue::glue;
use canonicalisation::network::open::{Boundary, OpenError, OpenKind, OpenNetwork, PortType};
use canonicalisation::network::{Exchange, Port, SlotGenerator, Wire};

/// A tensor with two open legs.
fn tensor(name: &str, antisymmetric: bool) -> Result<OpenNetwork, OpenError> {
    let kind = OpenKind {
        name: name.into(),
        slots: vec![PortType::self_dual("space"); 2],
        slot_generators: vec![SlotGenerator {
            pushforward: vec![1, 0],
            negative: antisymmetric,
        }],
        exchange: Exchange::Distinct,
    };
    let leg = |i| Wire::External { port: Port::new(0, i), label: i };
    OpenNetwork::new(vec![kind], &[name], 2, &[leg(0), leg(1)])
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let a = tensor("A", true)?;
    let Outcome::Answer(solved) = open(&a, Boundary::Free, 100)? else {
        return Err("needs more than 100 search nodes".into());
    };
    let view = solved.canon();
    let swap = Permutation::new(vec![1, 0])?;
    assert_eq!(view.stabiliser_order().to_u128(), Some(2));
    // There is no single sign. It depends on what happens to the legs.
    assert_eq!(view.coefficient().scalar(), None);
    assert_eq!(view.coefficient().with_legs(&swap), Some(Sign::Negative));

    for (name, antisymmetric) in [("S", false), ("B", true)] {
        let other = tensor(name, antisymmetric)?.analyse(Boundary::Free, 100)?;
        let joined = glue(&solved.piece(), &other.piece(), &[(0, 0), (1, 1)], 100)?;
        let sign = joined.piece().symmetry().sign();
        assert_eq!(matches!(sign, BoundarySign::Vanishing(_)), name == "S");
    }
    Ok(())
}
```

## What an answer holds

| Method | Meaning |
|---|---|
| `representative()` | The chosen member $c$ of the class |
| `transporter()` | One allowed move $t$ that takes your input $x$ to $c$ |
| `stabiliser()` | Allowed moves that fix your input, usually as generators |
| `stabiliser_order()` | The number of elements in that displayed group |
| `coefficient()` | The sign relating $x$ to $c$, or richer data for open legs and curvature |
| `convention()` | Which order chose $c$, and how moves act |
| `evidence()` | What was checked, and against which input |

**The displayed group acts first.** Every move from $x$ to $c$ is a fixer of
$x$ followed by $t$. In written order the set is $G_x\,t$. The same set is
$t\,G_c$, with symmetries of the representative acting last. Mixing the two up
gives wrong moves without any error, as the word example below shows.

**A zero sign is an answer.** An odd fixer makes a scalar term equal to
minus itself. A complete answer still supplies the representative, a transport
and the whole group. A witness check can establish zero even if some
transports are missing.

## Five kinds of input

### A signed word

The input is a list of labels and a list of signed moves. A move with tables
$p$ and $q$ gives $y_i=q(x_{p(i)})$. Positions are read backwards through $p$
and labels are mapped forwards through $q$.

```rust
use canonicalisation::answer::{Check, OrderEvidence, Outcome, Request, Strategy, Word};
use canonicalisation::{Generator, Sign};

/// First a, then b.
fn then(a: &Generator, b: &Generator) -> Generator {
    Generator {
        negative: a.negative ^ b.negative,
        positions: b.positions.iter().map(|&i| a.positions[i]).collect(),
        labels: a.labels.iter().map(|&j| b.labels[j]).collect(),
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Cyclic in three slots, antisymmetric in the last two.
    let moves = [
        Generator { negative: false, positions: vec![1, 2, 0], labels: vec![0, 1] },
        Generator { negative: true, positions: vec![0, 2, 1], labels: vec![0, 1] },
    ];
    let problem = Word { input: &[1, 0, 0], label_count: 2, generators: &moves };
    let request = Request {
        node_budget: 100,
        check: Some(Check::Complete { image_budget: 3 }),
    };
    let Outcome::Answer(answer) = problem.solve(request)? else {
        return Err("a budget was too small".into());
    };
    assert_eq!(answer.strategy(), Strategy::Cosets);
    let view = answer.canon();
    assert_eq!(view.representative(), &[0, 0, 1]);
    assert_eq!(view.coefficient().scalar(), Some(Sign::Zero));
    assert_eq!(view.evidence().order(), OrderEvidence::Exact);

    let (k, t) = (&view.stabiliser_generators()[0], view.transporter());
    let arrows = view.transports()?;
    assert!(arrows.contains(&then(k, t))?);
    // The other product is allowed, but it does not reach the representative.
    assert!(!arrows.contains(&then(t, k))?);
    Ok(())
}
```

`solve` first looks for two easy cases. If every move fixes the word, the
whole group survives. If there is one move and it squares to the identity on
every position and label, there are two words to compare. Otherwise the
[coset search](coset.md) runs. `strategy()` reports the choice. The answer is
the same mathematics in each case.

### An open network

`answer::open` is shown above. Use `Boundary::Pinned` if the legs keep their
names. `with_legs` returns the sign of transports **to the representative**
with the requested leg permutation, or `None` if there is no such transport.
For example, if the only transport exchanges two legs, asking for the identity
returns `None`. A reachable leg permutation gives zero exactly when an odd
symmetry fixes **every** leg. The [open network guide](open-networks.md)
covers gluing.

### A sparse graph

A coloured graph has unsigned vertex permutations as moves. All tables push
vertices forward. This example also compares two algorithms.

```rust
use canonicalisation::answer::{OrderEvidence, Outcome, SparseAnswer, covered};
use canonicalisation::sparse::Graph;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Vertex 0 is the middle of a path.
    let path = Graph::new(vec![0; 3], &[(0, 1), (0, 2)])?;
    let fast = SparseAnswer::solve(&path);
    let Outcome::Answer(proof) = covered(&path, 100) else {
        return Err("needs more than 100 refinement nodes".into());
    };
    let a = fast.check().ok_or("a map or an order is wrong")?;
    let b = proof.check_witnesses(&path).ok_or("a map or an order is wrong")?;
    // Each has its own order on graphs, so the representatives differ.
    assert_ne!(a.representative(), b.representative());
    // The groups act on the same input, so they can be compared there.
    assert_eq!(a.stabiliser_order(), b.stabiliser_order());
    let arrows = a.transports()?;
    for k in b.stabiliser_generators() {
        let kt: Vec<_> = k.iter().map(|&v| a.transporter()[v]).collect();
        assert!(arrows.contains(&kt)?);
    }
    assert_eq!(a.evidence().order(), OrderEvidence::LowerBound);
    Ok(())
}
```

### A quartic gluing

Join two pieces made of four-valent vertices. The view describes the closed
graph with the cut forgotten. Its coefficient has several readings of one
topology, and a zero in one leaves the others intact.

```rust
use canonicalisation::Sign;
use canonicalisation::glued::Gluing;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Two vertices joined by four lines.
    let answer = Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 3])?.analyse()?;
    let view = answer.canon();
    let readings = view.coefficient();
    assert_eq!(readings.scalar_weight.denominator, 48);
    assert_eq!(readings.alternating, Sign::Positive);
    assert_eq!(readings.exchange, Sign::Zero);
    // Exchange the two vertices.
    let t = view.transporter();
    let moved: Vec<_> = (0..8).map(|i| t[(i + 4) % 8]).collect();
    assert!(view.transports()?.contains(&moved)?);
    Ok(())
}
```

Signs that depend on the position of the cut stay on `Analysis`, for example
`marked_mixed()`. Run `cargo run --example glued` for all of them.

### A directed QED diagram

External lines and photons keep their names. A diagram without external legs
can still have symmetries.

```rust
use canonicalisation::Sign;
use canonicalisation::answer::{OrderEvidence, QedAnswer};
use canonicalisation::qed::{Edge, Graph};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // One electron circle with two crossed photons.
    let g = Graph { incoming: vec![], next: vec![1, 2, 3, 0], photon: vec![2, 3, 0, 1] };
    let answer = QedAnswer::solve(&g)?;
    let view = answer.check()?;
    assert_eq!(view.evidence().order(), OrderEvidence::Exact);
    assert_eq!(view.stabiliser().order(), 4);
    // The Wick sign belongs to the diagram. Relabelling never changes it.
    assert!(view.class().negative);
    assert_eq!(view.coefficient().scalar(), Some(Sign::Positive));
    // Mark one photon, for example as part of a subtraction.
    let marked = view.mark(&[Edge::Photon { left: 0, right: 2 }])?;
    assert_eq!((marked.canon().stabiliser().order(), marked.multiplicity()), (2, 2));
    Ok(())
}
```

## Read the evidence

A solver can be wrong and a file can be edited. Ask `evidence()` before relying
on a claim.

- `Claimed` is an assertion by whoever supplied the data.
- `Produced` was returned by a solver in this library. It has not been rechecked.
- `Checked` passed a test against your input. `checked_against()` returns that input.

The order has its own scale. `LowerBound` means that the displayed group has
exactly this order and that the true stabiliser may be larger. `Exact` means
that it is the whole stabiliser.

| Entry point | $t$ and the fixers | Least, and nothing missing | Order | Sign |
|---|---|---|---|---|
| `coset::canonicalise`, `coset::certify`, then `canon` | Produced | Produced | Produced | Produced |
| `Word::solve` without a check | Produced | Produced | Produced | Produced |
| `Word::solve` with `Check::Witnesses` | Checked | Produced | Lower bound | Checked if zero, otherwise Produced |
| `Word::solve` with `Check::Complete` | Checked | Checked | Exact | Checked |
| `Word::check` with `Check::Witnesses` | Checked | Claimed | Lower bound | Checked if zero, otherwise Claimed |
| `Word::check` with `Check::Complete` | Checked | Checked | Exact | Checked |
| `answer::open`, `OpenAnalysis::canon` | Produced | Produced | Produced | Produced |
| `SparseAnswer::canon`, `Coverage::canon` | Produced | Produced | Produced | Produced |
| `SparseAnswer::check`, `Coverage::check_witnesses` | Checked | Produced | Lower bound | Checked (always positive) |
| `check_sparse` | Checked | Claimed | Lower bound | Checked (always positive) |
| `glued::Analysis::canon` | Produced | Produced | Produced | Produced |
| `QedAnswer::solve` or `mark`, then `canon` | Produced | Produced | Produced | Produced |
| `QedAnswer::check`, or `check_qed` then `canon` | Checked | Checked, see below | Exact | Checked (positive by convention, no character field) |
| `check_qed_mark` then `canon` | Checked | Checked, see below | Exact | Checked (always positive) |

**These are Rust checks.** The complete check for words uses fresh stabiliser
chains and lists the orbit, with none of the search code. It does share the
library's stabiliser chains and reading of the action. The one for QED finds the
symmetries by a separate method, but tests that the representative is least by
running the producer's own traversal again. An error in shared code could pass
both times.

### Replay in Lean

A Lean checker with a proved definition is the stronger test. It gives its own
verdict, and no Rust view changes because of it.

```sh
mkdir -p target/guide
cargo build --locked --bins --example answer --example glued
(cd lean && lake build canon-answer-check canon-check canon-sparse-cover-check canon-glued-check)

# A signed word, first by listing at most two images and then by its search tree.
target/debug/examples/answer examples/negative.action 16 > target/guide/negative.answer
lean/.lake/build/bin/canon-answer-check examples/negative.action target/guide/negative.answer 2
target/debug/canon-coset examples/negative.action 100 > target/guide/negative.coset
lean/.lake/build/bin/canon-check examples/negative.action target/guide/negative.coset

# A graph with its complete refinement tree.
target/debug/canon-sparse-cover examples/coverage-fork.dimacs 10 > target/guide/fork.cover
lean/.lake/build/bin/canon-sparse-cover-check examples/coverage-fork.dimacs target/guide/fork.cover 10

# Two quartic vertices joined by four lines, with the first one on the left.
target/debug/examples/glued export target/guide/two.gluing target/guide/two.claim 1 4 5 6 7 0 1 2 3
lean/.lake/build/bin/canon-glued-check target/guide/two.gluing target/guide/two.claim
```

Replace the final `2` of `canon-answer-check` by `witnesses` for the weaker
scope or by `1` to see an inconclusive run. The exit code is 0 for accepted, 1
for rejected or malformed and 2 for inconclusive.

### When a budget runs out

`Outcome::Inconclusive` gives no answer at the requested level and no partial
view. `Exhausted::Nodes` refers to the search. `Exhausted::Images` means the
word witnesses passed but the replay needed more distinct unsigned words.
The exact requirement is the orbit size, including the input. A fixer needs
no extra image slot. A nonminimal image or an incomplete stabiliser can still
give an inconclusive verdict.

## Reuse an answer

**Is this move one of the transports?** Call `transports()` once and
`contains(&g)` as often as needed. Each query strips $t$ and sifts the rest
through a stabiliser chain. Open and QED answers have `contains_transport`.
`false` rules out a transport only if the displayed group is complete. With a
lower bound it means "not in the displayed set".

**Are two inputs equivalent?** Use the same frame, allowed moves and convention.
If $x\cdot t=c$ and $y\cdot u=c$, then $tu^{-1}$ takes $x$ to $y$. This
direction needs only verified transports. Different images rule out equivalence
only when both are canonical. To describe all moves as $G_x\,tu^{-1}$ using
the first answer, its displayed group must be the full input stabiliser.

| Input | Method |
|---|---|
| Words from `coset::canonicalise` | `transporters_to`, which also checks that the groups agree |
| Open networks | `OpenAnalysis::transports_to` |
| Tensor terms in graph order | `SparseCanonical::transport_to` |
| QED diagrams, marked diagrams | `qed::Canonical::transporter`, `QedMarked::transporter_to` |
| Graphs and quartic words | Follow one `transporter()` and invert the other, as below |

```rust
use canonicalisation::answer::SparseAnswer;
use canonicalisation::sparse::Graph;
use canonicalisation::{Generator, Sign, coset};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let flip = Generator { negative: true, positions: vec![1, 0], labels: vec![0, 1] };
    let group = std::slice::from_ref(&flip);
    let x = coset::canonicalise(&[1, 0], 2, group, 16)?;
    let y = coset::canonicalise(&[0, 1], 2, group, 16)?;
    let arrows = x.transporters_to(&y)?.ok_or("different orbits")?;
    assert_eq!((arrows.witness(), arrows.sign()), (&flip, Sign::Negative));

    let g = Graph::new(vec![0; 3], &[(0, 1), (0, 2)])?;
    let h = Graph::new(vec![0; 3], &[(0, 1), (1, 2)])?;
    let (a, b) = (SparseAnswer::solve(&g), SparseAnswer::solve(&h));
    let (a, b) = (a.canon(), b.canon());
    assert_eq!(a.representative(), b.representative());
    let mut back = vec![0; 3];
    for (v, &w) in b.transporter().iter().enumerate() {
        back[w] = v;
    }
    let g_to_h: Vec<_> = a.transporter().iter().map(|&w| back[w]).collect();
    assert_eq!(g.relabel(&g_to_h)?, h);
    Ok(())
}
```

**Do two algorithms give the same stabiliser?** In the same action and input
coordinates, check that the orders are equal and that each fixer $k$ from
one answer gives a transport $kt$ of the other, as in the graph example.
With verified subgroup orders this proves equality of the displayed groups.
Two equal lower bounds can still miss the same symmetries.
**Do not compare representatives from different conventions.**
`Convention::Sparse` and
`Convention::SparseCoverage` order graphs differently, and neither order is
that of a signed word. Even equal conventions do not show that two inputs were
given the same moves.

## Exchange a claim as text

`write_submission` writes a word answer without its input, group or evidence.
The reader has to supply those. For `examples/negative.action` the file is

```text
answer-v1
result - 0 1
transporter - 1 0 0 1
fixers 0
order 1
```

`result` gives the sign `+`, `-` or `0` and the word. Each move is a sign, the
position table and the label table, as in an [action file](protocol.md#actions).
`fixers` gives a count and then that many moves. Duplicate generators are
allowed. `order` is the decimal order of the group generated by those fixers.
The Lean reader uses the [same token rules](protocol.md#encoding-and-failure)
as the action file, including optional leading zeros. The signs of the moves
are essential data. The claim fixes the input word, since $x=c\cdot t^{-1}$,
but **not** the allowed group.

## Limits

- **Coefficients are signs.** The common type holds a sign or a sign for each
  leg permutation. Curvature coordinates are specific to `glued`. A general
  matrix action on coefficients needs the [coefficient tools](coefficients.md).
- **Open and quartic answers have no Rust checker** and stay at `Produced`.
  The Lean checker for an open network sees the
  [compiled word action](open-networks.md#what-is-proved-checked-and-tested).
  The generator exchanging only leg names has positive sign. A simultaneous
  slot exchange can contribute a minus sign.
- **Sparse checks give a lower bound.** Only the Lean replay of a `Coverage`
  shows that a graph is canonical and that no symmetry is missing. The ordinary
  sparse solver has no such replay and no node budget.
- **Signed tensor coverage has no common view.** [`TensorCoverage`](sparse-coverage.md#signed-tensor-coverage)
  returns producer claims without an `Evidence` record. Its Lean replay is the
  only check.
- **`mark` creates a fresh `Produced` answer**, even on a checked diagram.
  Checking the diagram does not check the mark. Use `check_qed_mark` with
  the caller's graph and edges, or [replay the claim in Lean](qed.md#marking-propagators).
  The Rust check repeats the producer's traversal. The Lean replay is independent.
- **A complete check of a word lists its orbit.** For a large orbit use a
  [coset certificate](coset.md) and `canon-check`. The Rust view of a
  certificate still says `Produced`.
- **Direct word strategies lack `transporters_to`.** It exists on the result of
  the coset search only. Call `coset::canonicalise`, or compose the tables.
- **Equivalence is not a linear identity.** Relations among several
  representatives and fusion with several outcomes are
  [separate structures](vision.md#what-must-survive-a-reduction).

The [proof](proofs/common-answer.md) states each claim with its assumptions and
the Lean theorem behind it, and lists what has only been tested.
