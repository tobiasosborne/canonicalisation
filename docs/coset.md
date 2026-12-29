# Certified least words without listing the orbit

Two sets of 64 interchangeable ports can be joined in $64!$ ways, all
equivalent. An orbit certificate would list every one. The coset
certificate for this problem has 127 nodes and proves the same minimum,
the possible signs and the exact stabiliser.

```sh
cargo run --bin canon-coset examples/negative.action 100 > target/negative.coset
lean/.lake/build/bin/canon-check examples/negative.action target/negative.coset
```

| Call | Result |
|---|---|
| [`coset::canonicalise`](../src/coset.rs) | Least word, sign, transporter, stabiliser generators and group orders |
| `coset::certify` | The same, with evidence for a reader that trusts none of it |
| `coset::write_certificate` | The evidence as `coset-v1` text |

Both functions take the input word, the number of labels, the generators
and a node budget. A search that needs more nodes fails with
`NodeBudgetExceeded`. There is no partial answer. `certify` applies the
budget twice, to the search and to the shorter pass that records it.

For moves of positions only, in nested equal blocks, [sorting](blocks.md)
is much faster.

## Why it can be short

The search assigns output positions from left to right. A node stands for
all moves that agree so far, a coset of a smaller and smaller group. It
goes on only where needed.

- A **lower bound** gives each position the least label it can still get.
  A node whose bound exceeds the best known word is dropped.
- A **symmetry of the input** found along the way exchanges some nodes.
  One of them stands for all. Equal factors and equivalent slots therefore
  cost one branch each and not a factorial number.
- A **repeated word** at the same depth has the same continuation.

The [proof](proofs/coset-search.md) covers these rules, the changes of
base and the early stop when building the group's chain.

## Certificate format

The text is a sequence of ASCII tokens like [action-v1](protocol.md). It
applies to an action supplied separately. Points are numbered in the order
positions, labels, two sign points. Elements act by pushforward and
products apply the left factor first. An element row is written as in an
action, `sign p[0..n) q[0..m)`.

```text
coset-v1
group <chain over the k generators of the action>
fixers F
<F element rows>
stabiliser <chain over the F fixers>
result SIGN w[0] ... w[n-1]
transporter <element row>
search R
<R nodes in preorder>
```

A `<chain>` has three parts.

```text
program P
* a b    or    / a b
strong S id[1] ... id[S]
levels L
base s E parent[1] gen[1] ... parent[E] gen[E]
```

- The program has $P$ rows. Element 0 is the identity, elements $1,…,k$ are
  the generators and each row defines the next. `* a b` is $ab$ and `/ a b`
  is $ab^{-1}$. Operands come earlier.
- `strong` names the strong generators. A level uses the first $s$ of
  them, which fix all earlier bases. The numbers $s$ do not increase.
- The $E$ edges of a level grow the orbit of its base. Entry 0 is the
  base. The edge `parent gen` applies strong generator `gen`, counted from
  zero, to an earlier entry and appends the image. The representative of
  the new entry is that of its parent times the generator.
- Levels with a single point are left out. The group order is the product
  of the numbers $E+1$.

The root node has depth 0 and the identity as its transport.

| Node | Meaning at depth $i$ with transport $t$ |
|---|---|
| `split C j… E a f…` | Children at depth $i+1$ for the orbit entries $j$, with transports $tr_j^{-1}$. Their nodes follow. |
| `leaf` | The remaining group fixes the word $x^t$. |
| `reuse q` | Node $q$, earlier in preorder and of the same depth, has the same word. |
| `prune` | The lower bound exceeds the result. |

Each of the $E$ pairs `a f` in a split reaches one more orbit entry. Start
with the list of children. Take entry $a$ of the list so far, move its
point by $t^{-1}kt$ where $k$ is fixer $f$, and append the entry of the
image. That move has to fix all earlier bases. Every orbit entry that is
still missing counts as a `prune` node. The writer always uses this short
form and never writes `prune`.

A reader has to check more than the syntax. All relations of both chains
must sift to the identity. Fixers must belong to the group and fix the
input. Every node must justify its claim, with bounds computed by the
reader. The [replay proof](proofs/coset-replay.md) states the full list.

## Cost and scope

The dense representatives of the chain take four bytes for each point and
orbit entry, which is cubic for a full symmetric group. Labels that no
generator moves and the input does not contain are free.

The number of nodes is not bounded by a polynomial. Large interchangeable
families are cheap. A large rigid network whose vertices look alike locally
can still take exponential time, so choose a budget.

[Measurements](measurements/coset-search.md) show the time on a few
families, the size of certificates, and the time Lean takes to replay them.
The Rust search is tested, not verified in Lean. Lean checks each certificate.
