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
