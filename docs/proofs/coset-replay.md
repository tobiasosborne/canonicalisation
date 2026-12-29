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

## Compact chain proof used by the command-line checker

**Given** the same action and original list $S$. The
[compact witness](../../lean/Canon/ChainProof.lean) supplies a program,
a list of strong generator indices, and one base, prefix length and
orbit tree per level. **Claim.** `ChainProof.certify_valid` proves
`Valid` on acceptance without building a reference chain.

**⟨1⟩1.** Start a table with identity followed by $S$. Append $ab$
or $ab^{-1}$ for two **earlier** entries, failing on a bad lookup.
Induction on the program gives membership in $⟨S⟩$ for every entry,
since the table materialisation function preserves values
(`execute_sound`). Selecting strong generators checks every index
(`select_sound`).

**⟨1⟩2.** Induct from the last level upward. The subgroup at each level
is generated by its active prefix $U$. The empty suffix uses the empty
prefix, which generates precisely the identity (`layers_sound`).

> **⟨2⟩1.** Check the orbit of the base under $U$ by
> [`checkOrbit`](orbit.md). The tree gives representatives in
> discovery order by [`representatives_spec`](build-chain.md).
> Distinctness and coverage give a transversal by `Transversal.of_orbit`.
>
> **⟨2⟩2.** Recursively verify the suffix over a prefix of $U$. Each
> next generator must fix this base. Thus the whole suffix subgroup
> lies in the true base stabiliser by closure.
>
> **⟨2⟩3.** Sift all orbit-edge corrections through that valid suffix.
> They generate the true base stabiliser by
> [`Schreier.generators_exact`](schreier.md). This proves the reverse
> inclusion by `Valid.cons_of_sifts`. QED.

**⟨1⟩3.** The top subgroup lies in $⟨S⟩$ by ⟨1⟩1. Require that every
member of $S$ sift through the whole chain. By ⟨1⟩2 it belongs to
the top subgroup, giving equality. The same argument applies separately
to the proposed fixer list. Finite program, index and layer lists
decrease structurally. Bad indices, overlong prefixes, duplicate bases,
empty discovery trees at explicit levels, failed orbit checks and nontrivial
residues fail closed. QED.

## Covering siblings by a retained fixer

**Given** the [coset invariant](coset.md) for an earlier key $(i,s)$
with residual subgroup $J$. The new key is $(i,t)$. **Claim.**
`Coset.Covered.transfer` preserves that invariant.

**⟨1⟩1.** Check $k∈H$, $x^k=x$ and $d=s^{-1}kt∈J$ by full and suffix
sifting. Retain $k$. The suffix is valid by `suffix_valid`, so
$kt=sd$ (`rule_sound`).

**⟨1⟩2.** For $h∈J$, $dh∈J$ and $s(dh)=k(th)$. If the earlier
induction gives a strictly worse image, then $x^{th}=x^{k(th)}$ is
also strictly worse by ⟨1⟩1.

**⟨1⟩3.** Otherwise $s(dh)=ju_0$ with $j$ generated by the retained
list, so $th=k^{-1}ju_0$. Closure under inverse and products proves the
required factorisation (`Covered.sound`). No equality of intermediate
words, no assumption of positive sign and no trust in the edge that
suggested $k$ is needed. QED.

## From a compact proof to the original action

**Given** a parsed `Problem` and a typed [compact proof](../../lean/Canon/CompactCoset.lean).
**Claim.** `CompactCoset.check_verified` proves
[`CosetCheck.Verified`](../../lean/Canon/CosetCheck.lean) for every
accepted pair. The conclusion includes `Canonical` on the caller's
original signed reachability relation, all transports, equality of the
**submitted** fixer subgroup with the full unsigned stabiliser, a zero
criterion, both group orders and the unsigned orbit count.

**⟨1⟩1. Establish the groups.** Validate the caller's word and
generators by [`validInput_iff`](action.md). Use the
[signed embedding](embedding.md) with its two sign points. Apply
`certify_valid` to the input generators and the submitted fixers $U$.
Reification of each push and pull by `Array.ofFn` agrees at every
index by `getElem_ofFn`, hence preserves signed elements
(`materialize_eq`). This discharges the normalisation premise.

**⟨1⟩2. Elaborate the preorder table.**

> **⟨2⟩1.** Assign the root transport $1$ and explicit child transports
> $tr_j^{-1}$. On an edge from child $p$ with fixer $k$, find the
> child whose point is $p^{t^{-1}kt}$ and propose a transfer from $p$.
> Insert a prune for each remaining child. For all prunes compute
> the independent minimum (`compute_checked`). Output the split last.
> Recursion shortens the chain suffix. Each step reads a node or fails.
> Reject leftovers, bad child indices, repeated targets, and reuse
> outside the earlier keys at the same depth.
>
> **⟨2⟩2.** No correctness of that elaboration is assumed. The
> [row verifier](coset.md) independently checks the derived rows,
> including the strict comparison, **all** children of each split and
> the transfer rule above. By ⟨1⟩1 and `bound_valid`, `Coset.verify_exact`
> gives a least image and its complete transporter coset, with retained
> list $R$ generating the true input stabiliser. QED.

**⟨1⟩3.** Sift each submitted fixer through the input chain and check
fixation directly. Thus $⟨U⟩$ lies in the true stabiliser. Sift every
element of $R$ through the second chain. By ⟨1⟩1 and ⟨1⟩2 the reverse
inclusion follows. Substitute group equality in the transporter and
stabiliser conclusions (`confirm_exact`). Reject any sign differing
from `resultSign` for $U$ and the submitted transporter.

**⟨1⟩4.** By `Exact.signs` and `Exact.zero_iff`, the result gives
precisely the attainable bits at the minimum and detects every odd
stabiliser. Use `Embedding.signed_orbit_iff` and `decode_step` to
translate both the minimum inequality and the signed fibre to
`Canonical` (`CosetCheck.canonical`). Hence any accepted orbit-v1
certificate gives the same answer (`Verified.agree`).

**⟨1⟩5. Count without enumerating the word orbit at runtime.**

> **⟨2⟩1.** `Valid.order_exact` gives the two chain products $M,N$,
> the latter for the full stabiliser by ⟨1⟩3. It contains identity,
> so $N>0$.
>
> **⟨2⟩2.** In the proof only, search the unsigned orbit with capacity
> $M$. A failure would give more than $M$ distinct images within the
> list obtained by acting with all $M$ elements, impossible. As in the
> chain proof, successful discovery gives a transversal. By
> `Transversal.order_mul` and uniqueness of order,
> $M=|x^H|N$. Apply `Nat.mul_div_cancel` and `Transversal.orbit_order`
> (`CosetCheck.orbit_order`). QED.

**⟨1⟩6.** Combine ⟨1⟩1–5 by `finish_verified` and
`CompactCoset.check_verified`. QED.

### Existence and boundaries

**Claim.** Every valid signed problem has an accepted **explicit**
certificate (`solve_complete`). The reference solver succeeds iff
the input is valid (`solve_iff`).

**⟨1⟩1.** Build a chain on all tagged points, with their count as the
point budget. The points cover the domain and distinguish identity by
`Embedding.fixes_points`, so `build_complete` applies.

**⟨1⟩2.** Apply `produce_complete` to ⟨1⟩1, taking the replay output
itself for $U$. Repeat ⟨1⟩1 on $U$. Every generator in $U$ fixes the
input by `verify_certified` and belongs to its own subgroup, hence
`confirm_of_replay` succeeds.

**⟨1⟩3.** Both chains pass `validate_iff`. The reference chooses
`resultSign` directly, so `checkExplicit` succeeds. Invalid inputs
fail its initial guard. This proves the claims and `explicit_verified`
gives the same result contract. QED.

This existence proof uses explicit levels and rows. Compact wire production
and resource budgets in Rust are tested separately. The soundness theorem
for compact acceptance starts with typed data. Tokenisation, file I/O,
native execution, orchestration and the correspondence of Rust to these
definitions remain outside the theorems.

### Hand replay

For [negative.action](../../examples/negative.action) the
[proof](../../examples/negative.coset) uses generator 1 in the program
table and generator 0 in the active prefix. The orbit of base 0 is
$[0,1]$. The two corrections are identities. The first child gives
$[1,0]>[0,1]$ and is pruned. The second gives the claimed image with
negative sign and trivial stabiliser. Removing the second child would
require pruning a tied bound, which fails.

```sh
lean/.lake/build/bin/canon-check examples/negative.action examples/negative.coset
```

## Sharing the orbit calculation across prunes

**Given** the same hypotheses as for concrete pruning.
**Claim.** [`OrbitColors.bound_valid`](../../lean/Canon/OrbitColors.lean)
discharges the pruning premise with one table per chain suffix. Each
calculated bound passes the independent orbit predicate of ⟨1⟩2 in
the first proof (`bound_checked`).

**⟨1⟩1. Compute the least point of each orbit.** Start each point in
its own colour. Process edges $i→i^g$ for each generator $g$. Join
different endpoint colours by repainting **all** entries of either
colour with their minimum.

> **⟨2⟩1.** Each entry is at most its index and belongs to that
> index's orbit. Initially use identity. A join decreases both colours
> weakly, and the old colours are joined by reversing the first
> endpoint's path, crossing the edge and following the second path.
> Use inverses and composition to preserve reachability (`Good.extend`).
>
> **⟨2⟩2.** Processed edges have equal endpoint colours. The next
> repaint is a function of old colour alone and equates the new
> endpoints, so equality persists (`join_at`, `colors_good`).
>
> **⟨2⟩3.** Equality therefore holds along every generated move by
> induction over identity, generators, multiplication and inverse.
> Conversely equal colours give a common reachable point by ⟨2⟩1.
> Thus colour equality is orbit equivalence. The common colour is
> reachable and no larger than any member (`color_iff`, `least`). QED.

**⟨1⟩2.** Write $P,Q$ for the position and label colour vectors.
Initialise bin $i$ with $Q(x_i)$, then lower bin $P(j)$ by $Q(x_j)$
for every $j$. Induction on the fold shows each bin still comes
from its own initial entry or a position mapping to that bin. Every
processed position bounds its bin from above (`bins_spec`).
For output $i$ read bin $P(i)$. Its initial position $P(i)$ lies in
$i$'s orbit, as do all other contributors by ⟨1⟩1. Each contributes
its least reachable label. The result belongs to the candidate set and
is no greater than any member, proving `bound_checked`.

**⟨1⟩3.** Build from the deepest suffix. The edges for the next
representative list precede those for the tail, so right folding
extends the existing vectors exactly (`extend_table`). Store the two
vectors under the remaining representative count. A suffix has the
same count as an earlier suffix only if the removed prefix contributed
zero representatives. Their concatenated representative lists are
then identical (`lookup_build`). Lookup is used only on chain suffixes.

**⟨1⟩4.** By ⟨1⟩3 the chosen table is correct. By ⟨1⟩2 its result
passes the independent check, hence `CosetBound.lower` proves validity.
Each edge list and each position list is finite. Cache construction
shortens the chain. QED.

## Shortcuts during Schreier sifting

**Given** a valid chain for subgroup $H$ and a candidate $g$.
**Claim.** [`ChainProof.strip_iff`](../../lean/Canon/ChainProof.lean)
accepts exactly $g∈H$.

**⟨1⟩1.** With no levels, validity gives triviality, and equality
with identity decides membership. Otherwise induct on the valid suffix.

> **⟨2⟩1.** If $g$ fixes the base it belongs to $H$ exactly when
> it belongs to the suffix subgroup. Recur unchanged.
>
> **⟨2⟩2.** If no representative matches, transversality excludes $g$.
> Otherwise strip the matched representative $r$. By
> [`IsSubgroup.strip_iff`](chain.md), membership is equivalent to
> $gr^{-1}$ belonging to the suffix. Accept identity immediately, and
> apply induction to every other residue.

**⟨1⟩2.** Both recursive cases shorten the chain. This proves the
claim, so the corrections test in `layers_sound` can substitute
`strip` for `sift` after establishing suffix validity. Applying
`materialize` to the input generators and representative array
preserves each element by `materialize_eq`. QED.

## Agreement on the signed state count

**Given** an accepted coset result, let $q$ be its unsigned orbit size.
**Claim.** [`Verified.signed_order`](../../lean/Canon/CosetStates.lean)
counts $2q$ signed states for sign zero and $q$ otherwise. This equals
the number of discovery rows plus one in any accepted orbit-v1 proof
of that problem (`agree_count`).

**⟨1⟩1.** Forgetting the validity proof on each word preserves
distinctness by subtype extensionality. By `unsigned_orbit_iff` the
resulting $q$ words are exactly those reachable with some bit
(`unsigned_words`).

**⟨1⟩2.** A reference orbit proof exists by `verify_exists` and agrees
on sign by `Verified.agree`. If both bits occur at a word, travel to
the negative state there, then take the positive state's return path
with bits flipped. This is an odd loop. Conversely prefixing any path
with an odd loop and flipping the path bits gives the opposite bit.
The [odd-loop criterion](signed.md) proves `both_iff`.

**⟨1⟩3.** In the zero case append both signed copies per word of
⟨1⟩1. Otherwise use the unique reachable bit by ⟨1⟩2. The resulting
list is duplicate-free, exhaustive and has the claimed length. Compare
it with the discovery list by `HasOrder.unique`. QED.
