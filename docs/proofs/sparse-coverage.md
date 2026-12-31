# Certifying a coloured graph by covering its refinement tree

**Namespace** [Canon.Sparse.Coverage](../../lean/Canon/SparseCoverage/Exact.lean).
The [guide](../sparse-coverage.md) describes the file and walks through
a three-vertex example. The [fast search](sparse.md) has a different tree.

**Given** a finite simple undirected graph $G$ on $[0,n)$ with named
natural colours. Maps push vertices forward. We compare maps only on
these vertices. In the [Lean model](../../lean/Canon/SparseCoverage/Graph.lean)
`Graph.Closed` means that every neighbour is in range. An `Iso` is a
bijection preserving colours and each row as a multiset. For closed
graphs with distinct neighbours this is equivalent to preserving and
reflecting adjacency (`iso_iff_edges`). The typed proof allows more
general closed rows, including multiplicities. Inverse maps require
source closure (`Iso.symm`), and maps compose by `Iso.trans`.

**Prove** that if `check G c = true`, the submitted image attains the
least key in the full tree below. Two accepted representatives are
literally equal iff the inputs are isomorphic. The submitted permutations
generate exactly the input automorphisms, their order is the claimed
integer, and composing them with the image gives exactly all transports.
For every closed graph and any choice of minimum leaf, some certificate
passes with at most $n^2$ generator tables.

## A. The order and its invariance

**⟨1⟩1. Define one round of [refinement](../../lean/Canon/SparseCoverage/Refine.lean).**
Initially use the input colours as names. Sort the signatures
$(a_i, |N_i|, \operatorname{sort}[a_j:j\in N_i])$ lexicographically.
The next name is the first index of the signature in that sorted list,
counting repeated smaller signatures (`indices_get`, `ranked_at`).
Append the number of vertices changing **numerical** name to the trace.
Stop at zero changes, including that zero, or after $n$ rounds per call.

> **⟨2⟩1.** The old name prevents any merger or reversal of cells.
> Equal signatures within a cell mean equal counts to every old cell.
> Thus an unchanged partition is equitable. A proper split increases
> the number of cells, so for $n>0$ there are at most $n-1$ consecutive
> proper splits. The empty partition is equitable too. This observation
> explains the refinement. Soundness only needs the specified capped
> procedure and its equivariance.
>
> **⟨2⟩2.** An isomorphism carrying names along preserves the signature
> at each vertex by closure and equality of sorted multisets
> (`signature_map`, `sorted_iff`). The entire sorted list therefore
> agrees. So do ranks and the number changed (`ranked_map`, `changes_map`).
> Induction on remaining rounds gives `refine_map`, including both ways
> to stop.

**⟨1⟩2. Define the [tree](../../lean/Canon/SparseCoverage/Tree.lean).**
Refine at the root. Keep an ordered prefix of chosen vertices and the
unused vertices. Take the entire unused cell of least name. For every
$v$ in it append $v$ and remove it from the unused list. A singleton
keeps the names and trace. Otherwise pin $v$ by replacing every $a_i$
by $2a_i+[i\ne v]$, then refine again. No unused vertex means a leaf.

> **⟨2⟩1.** The target is empty precisely at termination (`target_empty`).
> Each child removes one vertex (`child_size`), so $n+1$ calls along
> a path suffice. The concatenation of prefix and unused list remains
> a permutation (`Reach.valid`), hence the target has no repetitions
> and every leaf is a numbering (`Reach.distinct`, `Leaf.numbered`).
>
> **⟨2⟩2.** Related positions have corresponding prefixes, permuted
> unused lists, corresponding names and identical traces. By ⟨1⟩1 the
> roots are related. Minimum names and target cells correspond.
> Injectivity preserves the pin test, so ⟨1⟩1 gives related children
> (`related_start`, `Related.targets`, `pin_map`, `Related.child`).
> In particular an input automorphism fixing the prefix pointwise
> preserves the entire position (`Reach.fixed`).

**⟨1⟩3. Compare keys.** A leaf numbering $L$ lists input vertices
in output order. Its inverse $P$ gives the output position of each
vertex (`numbering.index`, `numbering.read`). Compare lists of words
lexicographically, first the entire trace, then the original colour
word in order $L$, then one sorted row of mapped neighbours per vertex
in order $L$. A proper prefix precedes its extension. Row boundaries
matter. The colour word and rows together are the
[literal code](../../lean/Canon/SparseCoverage/Numbering.lean).

> **⟨2⟩1.** Moving $L$ along an isomorphism preserves all positions of
> corresponding vertices and hence the code (`numbering.index_map`,
> `code_map`). Conversely equal codes give an isomorphism by matching
> corresponding positions (`code_iso`).
>
> **⟨2⟩2.** Induct down a leaf using ⟨1⟩2 and ⟨2⟩1. Every leaf moves to
> a leaf with exactly the same key (`Leaf.map`, `Leaf.transport`).
> Every descendant trace extends the current trace by construction
> (`refine_extends`, `Leaf.shape`). QED.

## B. Acceptance

**Assume** `check G c = true`. Let $L_0$ be the inverse of the submitted
image $P$, and $K$ the submitted trace followed by the submitted code.
Use the [local rules](../../lean/Canon/SparseCoverage/Cover.lean),
[replay](../../lean/Canon/SparseCoverage/Replay.lean) and
[input checks](../../lean/Canon/SparseCoverage/Check.lean).

**⟨1⟩1. Establish the initial conditions.** The checker verifies closure,
that $P$ is an isomorphism onto the proposed graph, and that every
generator is an input automorphism (`closed_iff`, `checkIso_iff`).
All generator words are therefore automorphisms (`Goal.legal.generated`).
The image and its inverse are numberings (`Verified.permutation`,
`Verified.base`). Replay must consume the entire stream and return the
claimed strictly positive count.

**⟨1⟩2. Prove the invariant `Covered G q s m`.** Every full-tree leaf
below position $s$ has key at least $K$. Every tie is $L_0$ mapped
pointwise by a word in the generators (`Goal.Accounts`). There are
exactly $m$ distinct tied numberings (`Size`). Induct on replay fuel.

> **⟨2⟩1. Leaf.** When no vertex remains, recompute the full key.
> A strictly greater key contributes zero. Equality contributes one
> only if the numbering is $L_0$ or the image of $L_0$ by one submitted
> generator. Anything smaller fails (`done_iff`, `Covered.done`,
> `finish_sound`).
>
> **⟨2⟩2. Cut.** Require the current trace to exceed the submitted
> complete trace strictly. By A⟨1⟩3 every extension also exceeds it.
> There are no ties (`Covered.cut`). A matching trace alone cannot
> justify discarding a branch.
>
> **⟨2⟩3. Copy.** Require an already processed sibling $u$, a generator
> fixing the prefix pointwise and sending $u$ to the new child $v$.
> By A⟨1⟩2–3 it carries all completions bijectively to completions at
> $v$, preserving keys. Its inverse fixes the prefix too (`Reach.back_fixed`).
> Pull a tie back, apply the old accounting word and append the
> generator. The count is unchanged (`Size.transport`, `Covered.copy`).
> An earlier copy can itself be the source.
>
> **⟨2⟩4. Split.** Check that the step vertices permute the target.
> A visit uses the induction hypothesis. Scanning steps left to right
> maintains coverage of every processed child by ⟨2⟩3 and the visit
> rule (`readStep_sound`, `scan_sound`). Each completion uses exactly
> one child, determined by the next vertex (`split_iff`,
> `Leaf.unique_child`). Add the disjoint counts (`Size.sum`,
> `Covered.split`, `branch_sound`). A forced singleton has the same
> count as its only child and consumes no record (`Covered.forced`).

Thus `replay_sound` proves the invariant for any successful read from
a reachable position with closure and legal generators. Applying ⟨1⟩1
at the root gives `sound`.

**⟨1⟩3. Attain the bound.** By positivity and ⟨1⟩2 some tie exists.
It is the image of $L_0$ by a generated automorphism. Transport it back
by the inverse using A⟨1⟩3. Thus $L_0$ itself is a leaf of key $K$ even
if never visited (`Verified.attained`). Its code is literally the
submitted code, including row order (`Verified.literal`). By ⟨1⟩2 it
is minimal (`Verified.minimum`).

**⟨1⟩4. Classify and bind.** For two accepted inputs, transport each
minimum to the other tree along an isomorphism and its inverse. By ⟨1⟩3
both inequalities hold, so the keys agree (`Verified.equal_keys`).
Conversely equal representatives give an isomorphism by composing the
first image with the inverse second image (`Verified.canonical`).
For the very same certificate this composite is the identity on the
input vertices (`Verified.bound_to_input`). Reordering stored neighbours
does not change the mathematical graph.

**⟨1⟩5. Recover the group and all maps.** Apply any automorphism to
the attained leaf. By A⟨1⟩3 it gives a tie. Its accounting word agrees
on all vertices since $L_0$ lists them all. The reverse inclusion is
⟨1⟩1 (`Verified.full`). Sending an automorphism table $h$ to $h(L_0)$
is therefore a bijection onto the ties, with inverse obtained by reading
that list at positions $P(i)$ (`numbering.pull`, `numbering.unpull`).
By ⟨1⟩2 the table count is exactly the claimed order (`Verified.order`).
For any isomorphism to the representative, following it by $P^{-1}$
gives an input automorphism. Hence precisely the maps $i\mapsto P(h(i))$
occur (`Verified.transports`). Together with ⟨1⟩3 this gives
`exact_result` and the transport claim. QED.

## C. Certificate existence and limits

**Assume** closure only. Use [Existence](../../lean/Canon/SparseCoverage/Existence.lean)
and [Complete](../../lean/Canon/SparseCoverage/Complete.lean).

**⟨1⟩1. Choose any winner.** A least leaf exists by comparing the
finitely many child minima, inducting on unused length by A⟨1⟩2
(`least_exists`). Its positions map to its literal display (`display_iso`).

**⟨1⟩2. Choose at most $n^2$ tables.** At a prefix of length $d$ on
the winner, let $u$ be its next vertex. If another tied numbering takes
$v$ next after that prefix, A⟨1⟩3 supplies an automorphism fixing the
prefix and sending $u$ to $v$. One such map per feasible $(d,v)$
suffices for all those ties, since the prefix and $u$ are fixed by $d$
(`link_exists`, `sufficient_exists`).

**⟨1⟩3. Build the stream.** Maintain that a directly visited subtree
containing a tie contains the selected winner. Visit its winning child
first, then copy every other child containing a tie from that child
by ⟨1⟩2. Visit losing children recursively. Forced choices preserve
the invariant. A visited tied leaf is the winner itself. Induction on
fuel constructs streams that leave any appended suffix untouched
(`branch_exists`, `stream_exists`). No trace cuts are needed.
B⟨1⟩2 makes the root count positive by the winner. Submitting that
count, the inverse numbering, display and stream proves `complete`.

**⟨1⟩4. Bound replay.** For a typed proof of length $B$, `bounded`
returns `none` iff the limit is below $B$ (`exhausted`), otherwise
exactly the result of `check` (`within`). Apply ⟨1⟩3 with budget $B$.
Conversely any acceptance implies closure by B⟨1⟩1. This is
`has_certificate`. QED.

The bound in ⟨1⟩2 counts tables, each of length $n$. It bounds neither
the stream nor the work of the [Rust search](../../src/sparse/coverage.rs).
The existence proof lives in `Prop`. No correctness premise about Rust
branch order, twin detection, backtracking or counting enters acceptance.
The [file tests](../../tests/sparse_coverage.py) exercise parsing and
native execution separately from the typed theorem. The
[Rust tests](../../tests/sparse_coverage.rs) also compare small groups
and isomorphism classes with exhaustive permutations.
