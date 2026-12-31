# Checking the whole sparse graph search

Use [the fast solver](sparse.md) when you need a labelling and witnesses.
Its witness check establishes a transport and a subgroup. Use **coverage**
when the caller must independently check that the graph is canonical,
the generators give the **whole** input group and the order is exact.
It runs a separate, bounded search. Both take simple undirected graphs
with named vertex colours.

## Try a three-vertex path

```sh
cargo build --locked --bin canon-sparse-cover
(cd lean && lake build canon-sparse-cover-check)
target/debug/canon-sparse-cover examples/coverage-fork.dimacs 2 > target/fork.cover
lean/.lake/build/bin/canon-sparse-cover-check examples/coverage-fork.dimacs target/fork.cover 2
```

The [input](../examples/coverage-fork.dimacs) has two indistinguishable
ends and one centre. Its DIMACS records use **one-based** vertices.
Start with `p edge N M`, supply each of the M edges once as `e U V`,
and optionally give each vertex one `n V COLOUR` record. Omitted
colours are zero. Blank lines and lines beginning with token `c` are
ignored. Numbers for the Rust producer must fit `usize`.

The proof uses **zero-based** vertices. Here it is in full.

```text
sparse-cover-v1
order 2
image 3 2 0 1
colours 0 0 0
row 1 2
row 1 2
row 2 0 1
trace 4 1 0 1 0
generators 1
gen 0 2 1
nodes 2
split 2 visit 1 copy 2 1 0
leaf
```

The first refinement gives names `2 0 0` and trace `1 0`. Choosing end
1 pins it before end 2. Refinement adds `1 0` and the remaining choices
are forced. The leaf lists vertices `1 2 0` in output order. Its inverse
is the displayed image. Generator 0 fixes the centre and sends end 1 to
end 2, so the second child contributes the same one minimum as the first.
Their sum is two. The transports to the displayed graph are `2 0 1` and
`2 1 0`. The checker reads the graph separately. Moving the centre to
another input vertex invalidates this proof even though the graph is
still a three-vertex path.

## What counts against the limits

- The producer requires a decimal node limit. It charges one per call
  to refinement, including the root and work later discarded when a
  symmetry is found. Forced choices and copying an existing branch cost
  no extra nodes. A limit of one fails on the path. On exhaustion it
  writes `inconclusive` to stderr, returns nonzero and emits no proof.
- The checker's optional decimal limit counts **proof records** after
  parsing. The default allows the supplied length. Exceeding the limit
  is inconclusive. An unreadable proof or a stream ending before a
  required visit is also unsuccessful. A false claim fails validation.
  Only exit zero with the verification result establishes the answer.
  A partial file cannot be used as evidence for a smaller group.
- The limits do not bound file size, memory, parsing time, work inside
  one refinement or the size of the integers. Search and proof size can
  be exponential. The [existence theorem](proofs/sparse-coverage.md)
  bounds the number of generator tables in *some* proof by $N^2$.
  It gives no runtime or proof-node bound for this producer.

## Rust and the common answer

```rust
use canonicalisation::answer::{self, Convention, OrderEvidence, Outcome};
use canonicalisation::sparse::Graph;

let g = Graph::new(vec![0; 3], &[(0, 1), (0, 2)]).unwrap();
let Outcome::Answer(proof) = answer::covered(&g, 2) else {
    panic!("expected the two-node proof")
};
let view = proof.canon();
assert_eq!(view.convention(), Convention::SparseCoverage);
assert_eq!(view.evidence().order(), OrderEvidence::Produced);
let checked = proof.check_witnesses(&g).unwrap();
assert_eq!(checked.evidence().order(), OrderEvidence::LowerBound);
let mut bytes = Vec::new();
proof.write(&mut bytes).unwrap();
```

[Graph::canonicalise_covered](../src/sparse/coverage.rs) returns
`Result<Coverage, sparse::Exhausted>`. Inspect `nodes()`, `proof_nodes()`
and `copies()` separately. [answer::covered](../src/answer/sparse.rs)
wraps exhaustion as `Outcome::Inconclusive(answer::Exhausted::Nodes { limit })`.

| Operation | Convention | What has been checked |
|---|---|---|
| `SparseAnswer::solve(&g).canon()` | `Convention::Sparse` | Solver claims only, `OrderEvidence::Produced` |
| `proof.canon()` | `Convention::SparseCoverage` | Proof available for replay, still `Produced` |
| `answer::check_sparse(&g, &target, &labelling)` | `Sparse` | The image, each generator and the generated subgroup order, `LowerBound` |
| `SparseAnswer::check()` or `proof.check_witnesses(&g)` | Retains the solver convention | Same witness checks, `LowerBound` |
| Lean accepts the original graph and `proof.write` output | Coverage order | Global canonicality, all transports and the exact full order |

`OrderEvidence::Exact` describes a complete replay inside the Rust
[answer API](../src/answer.rs). The external Lean verdict is separate.
It does not change a borrowed Rust view. Even an empty generator list
with order one can pass a witness check. In that case the displayed
coset certifies just one transport. In general apply a generated input
map $h$ first, then the image $P$, giving $v\mapsto P(h(v))$.

## File grammar and order

The [reader](../lean/Canon/SparseCoverage/Protocol.lean) accepts
whitespace-separated tokens. Uppercase quantities are unsigned ASCII
decimals. Braces followed by a count indicate repetition. There must
be no trailing tokens.

```text
sparse-cover-v1
order ORDER
image N {VERTEX}N
colours {COLOUR}N
{row DEGREE {NEIGHBOUR}DEGREE}N
trace T {CHANGED}T
generators K
{gen {VERTEX}N}K
nodes B
{BLOCK}B

BLOCK = leaf | cut | split S {STEP}S
STEP  = visit V | copy V U I
```

The image pushes input vertices to the representative. Its colours
and sorted adjacency rows are literal, in output order. Generators
are pushforwards on the **input**. The order is positive and can exceed
machine size.

Start with numerical colours. Rank vertices by old name, degree and
sorted neighbouring names. Each new name counts vertices with strictly
smaller signatures. Record how many names changed. Repeat until recording
zero or completing N rounds. Pick the least remaining name. If unique,
append that vertex without refining. Otherwise try every vertex of
that name. For choice V double all names and add one everywhere except
at V, then refine again. Minimise the list of words consisting of the
whole trace, the original colours in leaf order and all mapped sorted
rows. Use lexicographic comparison at both levels, with a proper prefix
smaller. This is a minimum over that tree's leaves.

Read the blocks in preorder, skipping forced choices.

- `split` lists the complete target cell exactly once, in any order.
  Its visited children follow the block in visit order.
- `copy V U I` consumes no child block. Generator I must fix every
  already numbered vertex and send earlier sibling U to V.
- `cut` requires the current trace to be strictly greater than the
  claimed complete trace.
- `leaf` requires a completed numbering. A tie must equal the inverse
  image list or its pointwise image under one listed generator.

The [structured proof](proofs/sparse-coverage.md) explains why these
rules suffice. The order can differ from the fast solver's order.
Across conventions compare the transported graphs via their maps
and compare symmetry groups in input coordinates. The [existing sparse
measurements](measurements/sparse.md) cover the fast route.
The [matched workload instructions](../benches/stability.md) include
coverage production and replay separately.

## Signed tensor coverage

**This mode is experimental.** Its acceptance theorem is proved. Its
replay is slow and has no work limit. On one family of cubic factors the
[recorded sample](measurements/signed-coverage.md) shows how the time
grows. Thirty cubic factors took one to two minutes in review runs.

For full-slot contractions, use the same commands with `--tensor` and
the **original written** `tensor-v1` file. No separate graph input is
needed. The [signed proof](proofs/sparse-tensor.md#exact-signed-coverage)
uses the graph on every slot, label and factor occurrence. This costs
more than the fast sparse witness. It checks which signed permutations
are actually allowed by the caller's declarations.

```sh
target/debug/canon-sparse-cover --tensor examples/zero.tensor 100 > target/zero.cover
lean/.lake/build/bin/canon-sparse-cover-check --tensor examples/zero.tensor target/zero.cover 100
```

The [example](../examples/zero.tensor) contracts a rank-two alternating
factor against two copies of a commuting even vector. Exchanging the
vectors and the two slots preserves the input with negative sign.
The checker reports sign zero and signed stabiliser order two.
The file still gives a word and a route to it. One negative fixer
precedes that route to give the other sign.

From Rust, `Space::canonicalise_sparse_covered(&monomial, node_limit)`
returns `Result<Outcome<TensorCoverage>, SparseError>`. The
[result](../src/sparse_tensor_cover.rs) provides `monomial()`, `word()`,
`sign()`, `layout()`, `transport()`, `stabiliser()`, `stabiliser_order()`,
`coverage()` and `write()`. These are producer claims pending replay.
On acceptance the signed stabiliser and all transports are exact in
the compiled normal frame. The sign includes the initial layout parity.
At zero both signs are attainable. A surviving sign rules out an odd
written loop under these rules. It says nothing about cancellation
by other equations.

The following header precedes one ordinary `sparse-cover-v1` proof.
Here W is the slot count and M counts all labels, including one hidden
label per factor. The checker derives both dimensions from the input.

```text
sparse-tensor-cover-v1
sign +|-|0
order SIGNED_ORDER
word {LABEL}W
transport MAP
fixers F
{MAP}F
sparse-cover-v1
...

MAP = +|- {POSITION}W {LABEL}M
```

Each map starts with one sign token followed by the position **pullback**
and label **pushforward**. Both tables start at zero. Map signs refer
to the normal layout. Positions precede labels in the graph input.
The graph image may reorder these vertices. The representative word
reads the canonical graph by owner number and then slot number within
each owner. Dummy pairs are numbered within type by the smaller
canonical endpoint, putting it first. Colours enforce fixed polarity.
Keep the declarations, normal kind list and pair counts when comparing
terms. For translations from `Graph::tensor` keep its (colour, degree)
palette too. This convention can differ from either the fast sparse
order or the lexical minimum.

A legal pure negative identity doubles the signed order relative to
the embedded graph order. The checker tests for this kernel separately.
For example two distinct vectors joined by one symmetric dummy have a
trivial graph group. Declaring the identity on the first vector with
negative sign gives signed order two and cancellation. Removing the
negative identity and reporting sign plus and order one still gives a
valid **graph** proof. The [tensor replay test](../tests/sparse_tensor_coverage.py)
checks rejection of that edit.

The graph budgets above still apply. The producer rejects restricted
slot groups. Both programs apply the [dense action size
guard](../src/tensor.rs) of $2^{26}$ estimated entries. Lean constructs
the incidence rows by scanning pairs of vertices and builds an exact
stabiliser chain for the declared group. The graph count and one
kernel membership test determine the signed order.
Neither step is bounded by the graph proof length. The size guard does
not bound the time either. Building the chain dominates and can take
minutes for products far below the guard. For large inputs needing only
witness evidence, keep using [`canon-sparse --witness`](sparse.md).
