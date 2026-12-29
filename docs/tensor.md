# Tensor monomials

The same product of tensors can be written in many ways. Declare how the
tensors and indices behave, and get one notation for each product, its
sign, and every symmetry that remains.

```rust
use canonicalisation::tensor::{Algebra, Grade, Metric, symmetry};

let mut algebra = Algebra::new();
algebra.index_type("V", Metric::Symmetric)?;
algebra.tensor("F", &["V", "V"], symmetry::antisymmetric(2), Grade::Even)?;
algebra.tensor("p", &["V"], Vec::new(), Grade::Even)?;

let term = algebra.canonicalise("p(b) F(b, a) F(a, c) p(c)", 1_000)?;
assert_eq!(term.to_string(), "-F(d0, d1) F(d0, d2) p(d1) p(d2)");
```

The number is a [search budget](#three-methods). `F(a, b) p(a) p(b)` gives
`0`, because exchanging both vectors and turning `F` round changes just
the sign.

## What counts as equal

There are four rules. Two products are equal if these lead from one to the
other, and a product is zero if they lead to its negative.

| Rule | Declared by |
|---|---|
| Permute the slots of a tensor, with a sign | Generators for each tensor |
| Exchange neighbouring factors, with a minus sign if both are odd | `Grade` for each tensor |
| Rename a pair of dummy indices | Always allowed within an index type |
| Exchange the two ends of a pair | `Metric` for each index type |

`Metric::Symmetric` exchanges ends freely. `Metric::Antisymmetric` changes
the sign, as for spinors with $φ^αχ_α=-φ_αχ^α$. With `Metric::None` an
upper index stays upper. Matrix products and traces fit this case.

An `operator` keeps its place among all operators, like a gamma matrix or a
quantum field. It still passes ordinary factors.

A `free` index occurs exactly once. A `component`, such as a time index
`0`, may occur any number of times. Neither is renamed.

**Not covered.** Identities with three or more terms, such as the cyclic
identity of the curvature tensor. Identities that hold in one dimension
only. Contracting with the metric tensor itself. A nonzero answer means
that these four rules do not make the product vanish.

## What you get back

[`Canonical`](../src/tensor/solve.rs) has more than the new notation.

| Method | Meaning |
|---|---|
| `sign`, `monomial` | The canonical form. Two nonzero products are equal up to sign iff these monomials are equal. |
| `transport` | Which slot and factor went where |
| `symmetries` | Generators of all symmetries of the input, each with its sign |
| `group_order`, `stabiliser_order` | Exact orders, however large |

Symmetries are kept for zero products as well. Equal factors without
slots count too. Three equal scalars have six symmetries, and two equal odd
scalars give zero.

The canonical form is the least one. Ordered factors come first as written,
the others follow in the order of their declaration. Then the labels are
compared from left to right. Names come before dummies.

## Three methods

`canonicalise` picks a method. All give the same word, sign and orders.

- **Slots.** This search names dummies in order of appearance and decides
  only what the next label depends on. A tensor may be symmetric or
  antisymmetric in all its slots, with any rank. Otherwise it may have up to
  128 slot permutations. That covers most products.
- **Blocks.** Products without contractions, if some other tensor has more
  slot permutations. This is [sorting](blocks.md).
- **Cosets.** The [general search](coset.md). It is used for contractions
  of these other tensors, and if the first search exceeds its budget.

The budget limits the nodes of each search. None is polynomial in all
cases. A budget that is too small gives an error and no answer.

`certify` always uses the coset search. Its evidence can be checked without
trusting any of this code. It can need far more nodes, and it refuses a
product whose action has more than $2^{26}$ table entries.
[Measurements](measurements/tensor.md) compare both with SymPy, and show
what evidence costs.

`cargo run --release --example tensor -- 3` lists the 13 scalars that three
curvature tensors can form.

## Command line

```sh
cargo run --bin canon-tensor -- --show examples/zero.tensor 100
cargo run --bin canon-tensor -- examples/zero.tensor 100 > target/zero.coset
lean/.lake/build/bin/canon-tensor-check examples/zero.tensor target/zero.coset
```

The last line prints `verified 0 32 2 3 0 1 1 4 0 2 1 3`. Lean reads the
tensors itself, builds the action and replays the certificate. See
[what it proves](proofs/tensor-replay.md). To extract the checked
representative, including for a cancelling product, use the following
command. The sign is reported by the ordinary check above.

```sh
lean/.lake/build/bin/canon-tensor-check --canonical examples/zero.tensor target/zero.coset
```

Other examples include [two odd scalars among even ones](../examples/scalars.tensor),
[ten structure constants on a graph](../examples/petersen.tensor), and
[a contraction of two four-forms and one three-form](../examples/chern_simons.tensor)
with an alternating tensor of rank eleven, $ε_{11}F_4F_4C_3$. The
last example replayed in about half a minute with a production budget
of one million nodes.

| Call | Output |
|---|---|
| `canon-tensor FILE NODES` | A `coset-v1` [certificate](coset.md#certificate-format) |
| `canon-tensor --answer FILE NODES` | The result on one line |
| `canon-tensor --canonical FILE NODES` | The canonical monomial as a `tensor-v1` file, without its sign |
| `canon-tensor --show FILE NODES` | The result for reading |
| `canon-tensor --action FILE` | The compiled [action](protocol.md#actions) |

The line has the sign, the group order, the stabiliser order, the number of
factors and the tensor of each, and the number of slots and the label of
each. A failure prints nothing on standard output and exits with status 1.

## File format

Tokens are separated by white space, and everything is counted from zero.
This is `F(1, 0) p(1) p(0)`, written with one factor `p` in front.

```text
tensor-v1
types 1
+ 2
kinds 2
commuting + 2 0 0 1
- 1 0
commuting + 1 0 0
names 0
factors 3
1 2
0 3 0
1 1
```

| Section | Row |
|---|---|
| `types T` | `M d` with the metric `+`, `-` or `0` for none, and the number of dummy pairs |
| `kinds K` | `C G a t… g` with `commuting` or `ordered`, the grade `+` or `-`, the rank, the type of each slot and the number of slot moves. The moves follow as `sign p…`, where new slot `i` takes the index of old slot `p[i]`. |
| `names F` | `free t` or `fixed t`, where `fixed` marks a component |
| `factors N` | `k l…` with the tensor and the label in each slot, in written order |

The labels `0` to `F-1` are the names. Then each pair has two labels, first
its upper end and then its lower one. All pairs of type 0 come first, then
those of type 1, and so on.

A reader rejects a slot move that is not a permutation or mixes types, a
label of the wrong type, and a free name or an end of a pair that does not
occur exactly once.

## The compiled action

The slots in normal order are the positions of a word. Its labels are those
of the file, followed by one hidden label for each factor. Hidden labels
never occur in the word. They make an exchange of two factors visible even
if these have no slots.

The generators come in this order.

1. For each factor in normal order, each of its slot moves.
2. For each two neighbouring commuting factors of the same kind, their
   exchange. It swaps their slots and hidden labels.
3. For each pair whose type has a metric, the exchange of its ends.
4. For each two neighbouring pairs of one type, their exchange.

Bringing the factors into normal order may already change the sign. This
sign is not part of the action. `Layout::negative` has it, and the Lean
checker computes it again.

The [proof](proofs/tensor-model.md) shows that this action describes the
four rules exactly, and that the first method finds the least word. The Rust
code itself is tested, not verified.
