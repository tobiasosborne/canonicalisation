# Replay of signed coset certificates

## Concrete pruning

**Given** a word $x:[n]→[m]$, a signed permutation group $J=⟨D⟩$
acting in written order and a proposed bound $b$ of the same type.
For $h∈J$ write $p_h,q_h$ for its position and label pushforwards.
The unsigned action is $x^h_i=q_h(x_{p_h^{-1}(i)})$.
See [the executable bound](../../lean/Canon/CosetBound.lean).

**Claim.** `CosetBound.check` accepts exactly the coordinate minima

$$b_i=\min\{q_v(x_{p_u(i)})\mid u,v∈J\}.$$

An accepted bound satisfies $b≤x^h$ in lexicographic order for every
$h∈J$ (`lower`, `bound_valid`).

**⟨1⟩1. A projected search lists the entire point orbit.**

> **⟨2⟩1.** On $[k]$ the [search](search.md) has capacity $k$.
> Failure would give a duplicate-free list longer than $k$ contained
> in `finRange k`, impossible by the subset length bound.
>
> **⟨2⟩2.** On success `search_discovery` and
> [`checked_orbit`](schreier.md) identify membership with the full
> generated orbit. This includes inverses (`mem_orbit`). QED.

**⟨1⟩2.** For output $i$ flatten the label orbits of the letters at
all positions in $i$'s position orbit. Twice applying ⟨1⟩1 gives the
displayed set, by `mem_candidates`. It includes $x_i$ by identity.
`List.min?_eq_some_iff` now gives `check_iff`. Empty words require
no queries.

**⟨1⟩3.** For a real residual move $h$ take $u=h^{-1},v=h$ in ⟨1⟩2.
Hence $b_i≤x^h_i$ for each $i$. Induct on the word length. A strictly
smaller head settles the comparison, and equality leaves the tails.
This proves the claim (`lex_of_pointwise`, `lower`). QED.

The bound need not itself be attainable. For a diagonal swap of both
positions and labels on $[0,1]$, the word is fixed but the bound is
$[0,0]$. Only strict separation from the incumbent permits pruning.

## Validating a foreign chain

**Given** a right action $B$ of a group with decidable equality on a
finite point set with decidable equality, a list covering the points,
generators $S$ and proposed levels $L$. The budget is the length of the
point list. **Claim.** [`ValidateChain.validate_iff`](../../lean/Canon/ValidateChain.lean)
accepts exactly [valid chains](chain.md) for $⟨S⟩$.

**⟨1⟩1.** [Build a reference chain](build-chain.md) on the proposed
bases. On success it has those bases and is valid. If the proposed
chain is valid, induction through its stabilisers gives `Fits` by using
the point list at every level and the terminal witness at the end
(`fits_of_valid`). Hence construction then succeeds.

**⟨1⟩2. Compare candidate and reference by induction on the reference.**

> **⟨2⟩1.** The empty reference requires an empty candidate and proves
> the terminal condition. A length or base mismatch fails.
>
> **⟨2⟩2.** At a common base, sift each submitted representative in
> the **current reference suffix**. By `Valid.sift_iff` this is exactly
> membership in the current subgroup. Require distinct images and an
> image matching every reference image. These tests are necessary by
> transversality. Conversely each group image matches a reference
> image, hence a submitted one, proving transversality.
>
> **⟨2⟩3.** Both next subgroups are therefore the stabiliser of the
> same base in the same subgroup. Apply induction there. QED
> (`compare_iff`).

**⟨1⟩3.** Combine ⟨1⟩1 and ⟨1⟩2. All recursions descend finite lists
or use the bounded chain constructor. Even with a smaller budget,
success still proves validity by `validate_sound`. QED.

## Construction without an assumed minimum

**Given** a [valid chain](chain.md) for a subgroup $H$ and a right action
on linearly ordered objects with decidable equality and comparison.
**Claim.** [`Coset.produce_complete`](../../lean/Canon/ProduceCoset.lean)
constructs a trace accepted by [`Coset.verify`](../../lean/Canon/Coset.lean)
with any bound checker. This is a completeness witness for the proof
system. Its cost may include every element of $H$.

**⟨1⟩1.** Traverse in postorder. At suffix $L$ of depth $i$ and prefix
$t$ emit a collapse if all remaining representatives fix $x^t$.
Otherwise emit one subtree per next representative $r$ at $tr^{-1}$,
then a split. The empty suffix always collapses. Each recursive call
shortens the suffix. Every returned list contains at least its final
row (`postorder_ne_nil`).

**⟨1⟩2.** Suppose $t∈H$ and $c$ is no larger than any visited image.
By suffix induction, replay succeeds over any earlier table, extending
it and inserting $(i,t)$ (`replay_postorder`).

> **⟨2⟩1.** Sifting succeeds by validity and $t∈H$. A collapse passes
> by ⟨1⟩1 and the hypothesis on $c$.
>
> **⟨2⟩2.** At a split, $r∈H$ by `Valid.members`, so $tr^{-1}∈H$.
> Induction applies to the child with the restricted inequality.
> Replay distributes over concatenation by list induction
> (`replay_append`). Induction on the representative list accumulates
> all child keys without losing old ones (`replay_many`). This discharges
> the parent split. QED.

**⟨1⟩3.** Choose the least visited image by ⟨1⟩1 and take the first
row attaining it. Apply ⟨1⟩2 at $(0,1)$ with an empty table. The chosen
transport sifts because every replayed transport sifts (`replay_sifts`).
It reaches the chosen image by construction. The root is present by
⟨1⟩2, giving `verify_postorder` and the claim. No pruning or reuse is
required for existence. QED.
