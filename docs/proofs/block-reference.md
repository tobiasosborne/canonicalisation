# Signed block minima and fibre counts

The [Lean reference](../../lean/Canon/Blocks.lean) handles consecutive
rows and full signed exchanges of copies. It uses insertion and keeps
a single summary at each recursive call. Run `make block-check` for
a comparison against Rust sorting and an independent closure of the
adjacent-exchange generators.

**Given** a shape $S$ and a word $x$ of its width. Letters are ordered
natural numbers, with no relabelling. The labelled choices are as follows.

- A single slot or the empty row has one choice, of positive sign.
- A row has independent choices in its children. The order of children
  cannot change.
- For $r$ copies with exchange sign $e$, make one independent choice
  per original occurrence and then permute the occurrences. Add the
  child sign bits and $e$ times the permutation parity modulo two.

A family lists one signed image per choice. Two distinct choices can
contribute equal entries. For a nonempty family define its summary
$(c,s,N,M)$ by the least word, the **set** of attainable signs at that
word, the number of entries, and the number attaining $c$. The sign set
is encoded by `+`, `-` or `0`, the last meaning both.

**Claim.** [`Blocks.blocks_exact`](../../lean/Canon/Blocks.lean)
and `check_complete` compute exactly this summary on exactly the legal
shapes and lengths. [`run_exact`](../../lean/Canon/BlockProtocol.lean)
also checks the supplied alphabet. A copy count above one with
zero-width child is illegal, even underneath a zero count. Such a
permutation could be invisible in a pure position action.

## Summary operations

**⟨1⟩1.** A singleton has summary $(x,+,1,1)$. For a disjoint choice,
add the totals. A strict winner keeps its sign set and multiplicity.
On a tie take the union of signs and add multiplicities. This follows
by filtering a concatenated list at the minimum
([`single_exact`, `choose_exact`](../../lean/Canon/BlockSummary.lean)).

**⟨1⟩2.** Suppose the product rule $f$ takes the two minima to a
minimum and equality there requires equality at both inputs.

> **⟨2⟩1.** Each minimum is attained, so this product is attained.
> All pairs reaching it come from the Cartesian product of the
> minimum fibres. Thus $M=M_1M_2$ and $N=N_1N_2$.
>
> **⟨2⟩2.** The attainable sign set is the XOR of the two sets and
> the extra sign bit of this branch. Exhausting the three possible
> sets on each side proves the Boolean rule (`product_sign`).
> Together these give `combine_exact`. The unary analogue preserves
> both counts and signs (`project_exact`). QED.

## Induction over the shape

**⟨1⟩3. Rows.** Splitting at the left width gives two children of
the required lengths. Every left result has that same width. Thus
lexicographic order compares the left part first, then the right.
Equality splits at that same offset, so ⟨1⟩2 applies
([`append_exact`](../../lean/Canon/BlockInsert.lean)).

**⟨1⟩4. Copies.** For zero copies the empty list is the sole result.
For $k+1$ copies recurse on the final $k$ and insert the first at
one of the $k+1$ positions.

> **⟨2⟩1.** Removing the first labelled occurrence recovers its
> insertion position and the order on the other occurrences uniquely,
> even when words coincide. Insertion at $i$ crosses $i$ occurrences,
> so its extra sign is $e(i\bmod 2)$.
>
> **⟨2⟩2.** For fixed $i$, insertion respects the two comparisons and
> reflects a tie. Induct on $i$. At zero use the head comparison.
> Otherwise a strict head comparison decides the lists. Equal heads
> reduce to the induction hypothesis (`insert_order`).
>
> **⟨2⟩3.** Apply ⟨1⟩2 for each position and ⟨1⟩1 across positions.
> The outputs are rectangular lists of $k+1$ equally wide words.
> The total is $(k+1)N_S N_k$, hence $r!N_S^r$ for $r$ copies
> (`insert_exact`, `rectangle_insert`, `interleave_length`).
>
> **⟨2⟩4.** Flattening rectangles preserves comparisons and reflects
> ties by successive fixed-width splits. Apply the unary part of
> ⟨1⟩2 (`flatten_exact`). QED.

**⟨1⟩5.** The slot and empty cases use ⟨1⟩1. Steps ⟨1⟩3–4 give the
induction steps, including the output widths (`solve_spec`). All
recursions decrease the shape, the number of remaining copies, or the
position bound. The shape and length checks establish the claim. QED.

## Interpreting the multiplicity

**Given** a subgroup $H$ acting on the right, a Boolean character and
a bijection from labelled choices to $H$ preserving signed images.
[`Realises`](../../lean/Canon/BlockAction.lean) states the latter as
a permutation of lists with one entry per group element.

**Claim.** `Blocks.Exact.action` gives $|H|=N$, $|H_x|=M$ and a
witness to the [exact coset contract](coset-replay.md), including the sign.

**⟨1⟩1.** Transfer the comparison, both sign memberships and the
lengths by the list permutation. In particular there is a move $t$
to $c$. Filtering at $c$ leaves exactly $M$ distinct moves.

**⟨1⟩2.** Right multiplication by $t^{-1}$ bijects those moves with
$H_x$, with inverse $k↦kt$. The resulting list generates $H_x$
because it contains all its elements. Apply the [torsor law](open.md)
and `Coset.Exact.signs`. A three-case sign is determined by its two
memberships. QED.

For the specified slot, row and copies action the usual position
interpretation has this bijection. Induct on the shape. Disjoint row
intervals recover the independent moves by restriction. Positive-width
copies recover the occurrence permutation from the source intervals of
their images, then each child move by restriction. Zero or one empty
copy has no exchanges. Adjacent exchanges generate each top permutation
by ⟨1⟩4.1, and each occurs with the required parity. Thus distinct
histories are distinct moves, and all allowed moves occur.

The last paragraph is a paper identification of the representation.
Lean proves the summary for the labelled denotation unconditionally
and the group interpretation under `Realises`. The reference prints a
summary. It does not construct an explicit list of all moves. The
implementation compares every possible insertion of a minimum into a
list of minima, which can take cubic time in the copy count. Rust uses
a different algorithm. The reference refuses Rust's arbitrary `cell`
extension. The test corpus includes both $66!$ and $128!$ and a
zero-width rejection.
