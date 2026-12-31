# Sparse graphs and full-slot tensor contractions

Use this path when equality up to relabelling, the sign and the symmetries
are wanted, and the particular ordering of the canonical word is free.
For a lexical minimum continue to use [the tensor API](tensor.md). The
two representatives can differ by a negative transport.

The commands below use the fast witness path. To independently check
**global canonicality, every transport and the exact automorphism order**
on a caller-supplied graph, use the separate bounded
[coverage search and checker](sparse-coverage.md). It has its own
labelling order. Compare transported graphs and groups on the input
when crossing conventions.

The optional [signed coverage mode](sparse-coverage.md#signed-tensor-coverage)
replays full-slot products against the written input. It checks the full
signed stabiliser, all transports and whether a negative loop exists.
It uses a dense chain and has a size guard. The fast commands below
remain available without that guard.

```sh
cargo build --locked --release --bin canon-sparse
(cd lean && lake build canon-sparse-check)
python3 benches/frontier.py
target/release/canon-sparse --graph target/frontier/petersen.dimacs
target/release/canon-sparse --answer target/frontier/petersen-alternating.tensor
target/release/canon-sparse --witness target/frontier/petersen-alternating.tensor > target/petersen.witness
lean/.lake/build/bin/canon-sparse-check target/frontier/petersen-alternating.tensor target/petersen.witness
python3 tests/sparse_replay.py target/release/canon-sparse lean/.lake/build/bin/canon-sparse-check
```

Append `--public` to the last command after fetching the [pinned
archives](frontier.md). This checks the six additional hard examples
under both slot characters in both notations, then repeats the original
with the two-generator presentation of `Graph::tensor`. It does not run any
external graph solver. See the [process measurements](measurements/sparse.md)
for timings, memory, output sizes and Traces comparisons.

## Library

```rust
use canonicalisation::sparse::Graph;
use canonicalisation::tensor::Space;

let g = Graph::new(vec![0; 4], &[(0,1), (0,2), (0,3)])?;
let lab = g.canonicalise();
let rep = g.relabel(&lab.image)?;
assert!(lab.check_witnesses(&g, &rep));
assert_eq!(lab.order.to_string(), "6");

let (palette, doc) = g.tensor(true);
assert_eq!(palette, [(0,1), (0,3)]);
let space = Space::new(doc.declarations)?;
let a = space.canonicalise_sparse(&doc.monomial)?;
assert_eq!(a.sign(), canonicalisation::Sign::Zero);
# Ok::<(), Box<dyn std::error::Error>>(())
```

The star vanishes because exchanging two leaves acts by a single odd
permutation at the centre. The palette assigns kinds by (colour, degree).
Keep it when comparing values translated from graphs. Adjacency lists
use increasing neighbour order. In the other direction the typed solver
retains the *written* slot order, even after arbitrary dummy renamings.

- [Graph](../src/sparse.rs) accepts every simple undirected graph.
  Colours are named integers. `image[v]` is the canonical number of
  input vertex `v`. Generators act on the input. For each generated
  `h`, the map `v ↦ image[h[v]]` goes to the representative.
  `check_witnesses` checks the displayed subgroup. These maps exhaust
  the transports only if the subgroup is the full input group.
- [Space::canonicalise_sparse](../src/tensor/sparse.rs) checks the
  ordinary declarations and product. Every used kind must have the full
  slot group. A proper subgroup such as Riemann symmetry gives an error.
  Both symmetric and alternating kinds can occur, as can odd grades,
  ordered factors, loops, multiple contractions, free and component
  labels, antisymmetric metrics and pairs with fixed polarity.
- `SparseCanonical` retains the unsigned monomial even at zero. Its
  sign is relative to the written input. Transports use the normal
  layout and the conventions of `Compiled`. Inspect the compact graph
  maps with `labelling()`, their signs with `generator_signs()`, or
  expand one route at a time with `transport_generator()` and
  `symmetry_generator(i)`. A contradictory local sign assignment adds
  a final negative identity. `transport_to(&other)` composes through
  the common representative. To get its written sign, XOR the two
  layout signs into the returned generator sign.

## Command line

`--graph` reads DIMACS `p edge n m`, `n v colour`, `e u v`. Input
vertices start at one. Missing colours are zero. The answer has the
following grammar, with **zero-based** pushforwards throughout.

```text
sparse-graph-v1
order DECIMAL
image N P[0] ... P[N-1]
generators K
gen G[0] ... G[N-1]       (K rows)
```

All other modes read `tensor-v1`. The `--answer` line has the same
grammar as `canon-tensor --answer`, with the graph-order word.
`--canonical` writes that unsigned word as a tensor document.
`--witness` writes a compact bundle without the huge move-group order.

```text
sparse-tensor-v1
sign +|-|0
word WIDTH LABEL ...
image N +|- P[0] ... P[N-1]
generators K
gen +|- G[0] ... G[N-1]
move +|- COUNT FROM TO ...
```

Each of the K records uses either `gen` or `move`. The latter lists only
moved points, in strictly increasing source order. The first map acts
from normal input order to canonical order. Later maps preserve the
normal input. An input factor comes first at its normal place. In the
general encoding its flags follow the factor vertices in flat slot order.
The signs on maps exclude the initial layout sign.

For example, take two distinct commuting even vectors, one symmetric
dummy, written in kind order with label 1 on the first and 0 on the
second. The sole graph edge has unlike endpoint colours. The only map
is the identity on the vertices. A positive dummy flip yields the word
0 1. Its complete witness is

```text
sparse-tensor-v1
sign +
word 2 0 1
image 2 + 0 1
generators 0
```

Changing the image sign to minus makes replay fail. No declared pull
or dummy operation has that sign. The [replay test](../tests/sparse_replay.py)
executes this example, including the mutation. It also checks the
Petersen contraction with a transposition inserted into the vertex map.
This remains a permutation, but no two Petersen vertices are twins.
The map fails the incidence check. Swapping two labels in one displayed
row without updating the transport sign fails even when the answer is
zero, since a specific path and its sign are being checked.

The [graph tests](../tests/sparse.rs) compare with exhaustive permutations
on small graphs. A separate enumerator extends partial bijections along
edges. It checks full orders on cubic graphs and on the 16-vertex rook
and Shrikhande graphs. Both have degree six and two common neighbours per
pair, yet the orders are 1,152 and 192 respectively. [Tensor tests](../tests/sparse_tensor.rs)
expand the compact routes on small cases, check membership in the
independently compiled dense group, compare group orders and transport
to the common lexical word, and verify idempotence in graph order.

## Evidence and limits

Read the [graph proof](proofs/sparse.md) and [signed lift and Lean
replay proof](proofs/sparse-tensor.md). The fast tensor checker uses the caller's
input to prove actual written transports and negative loops. It proves
that the displayed transport preserves all factor kinds and paired-label
adjacencies. It also proves a lower bound on the number of distinct
automorphisms of that graph generated by the submitted loop records,
without receiving a claimed order.
The replay test compares this number with the external orders.
A shortened list of legal loops may pass with a smaller bound. The
proposal mechanism targets the simple graph fragment with commuting
even kinds and a symmetric dummy type. It supports adjacent transpositions
in order or the first transposition and a left rotation. It may
refuse other valid inputs. It does not prove minimality, fullness of the
stabiliser, or absence of an odd loop. For this path those conclusions
use the paper arguments about production. The public exact group
orders give independent comparisons. On graphs, the [coverage
proof](proofs/sparse-coverage.md) discharges minimality and full
generation for its own tree on successful replay.

The direct graph stores adjacency, with four vertex arrays per live
search depth and a vertex permutation per reported generator. A general
contraction may add one vertex per slot. The optional plane reduction
uses a bounded join and meet table for orders 2 through 24. No bound
on depth or number of search nodes is promised. Rigid highly regular
graphs and large groups without a recognised reduction can be expensive.
The full move order is constructed only on request. The independent
stabiliser-chain check can have cubic storage in graph degree.
