# Symmetries of alternating cycles

**Module** [Canon.CycleSymmetry](../../lean/Canon/CycleSymmetry.lean)

A colour-preserving symmetry of one alternating cycle is determined by the
image of one edge. The two possible directions give different signs exactly
when the half-length is odd. On a disjoint union we can choose the direction
on each cycle separately.

## Hypotheses, conventions and claims

**H1.** A point is an edge. Its two endpoints have different colours.
Each endpoint is incident with exactly two edges. The functions $L$ and
$R$ return the other edge at the left and right endpoint, respectively.
They are fixed-point-free involutions and may agree. An [`Auto`](../../lean/Canon/CycleSymmetry.lean#L54) is a
two-sided bijection commuting with each function. This keeps the sides
distinct and allows parallel edges to be exchanged. Products apply the
first map and then the second. Composition, identity and inverse stay in
this set by [`Auto.mul`](../../lean/Canon/CycleSymmetry.lean#L73), [`Auto.one`](../../lean/Canon/CycleSymmetry.lean#L70) and [`Auto.symm`](../../lean/Canon/CycleSymmetry.lean#L78). The group laws
follow pointwise by [`Auto.mul_assoc`](../../lean/Canon/CycleSymmetry.lean#L83), [`Auto.one_mul`](../../lean/Canon/CycleSymmetry.lean#L84), [`Auto.mul_one`](../../lean/Canon/CycleSymmetry.lean#L85),
[`Auto.symm_mul`](../../lean/Canon/CycleSymmetry.lean#L86) and [`Auto.mul_symm`](../../lean/Canon/CycleSymmetry.lean#L87).

**H2.** A normalised cycle of half-length $k>0$ has edge set
$E_k=(\mathbb Z/k)\times\{0,1\}$, represented by [`Port`](../../lean/Canon/CycleSymmetry.lean#L93). Write

$$
L(i,b)=(i,1-b),\qquad R(i,1)=(i+1,0),\qquad R(i,0)=(i-1,1).
$$

All first-coordinate arithmetic is modulo $k$. The base is $(0,0)$.
The Lean definitions are [`left`](../../lean/Canon/CycleSymmetry.lean#L97), [`right`](../../lean/Canon/CycleSymmetry.lean#L99) and [`base`](../../lean/Canon/CycleSymmetry.lean#L104).

**H3.** A family is given by a bound $d$ and multiplicities
$m_k\ge 0$ for $1\le k\le d$. In [`Edge`](../../lean/Canon/CycleSymmetry.lean#L496), the index $i$ in
$\mathrm{Fin}(d)$ represents $k=i+1$, with $m_k=\mu(i)$. An edge has
coordinates $(i,j,p)$ for $0\le j<m_k$ and $p\in E_k$. Both mate maps
act on $p$ alone. The empty family is allowed.

**H4.** A sign bit of one means negative. For each left pair choose a
first slot and a second slot. XOR one bit per source pair, equal to one
when its first slot goes to a second slot. Whole-pair exchanges with no
slot reversals are positive. See [`LeftPairs`](../../lean/Canon/CycleSymmetry.lean#L988) and [`LeftPairs.negative`](../../lean/Canon/CycleSymmetry.lean#L1230).

**Prove**

- **C1.** A single cycle has exactly $2k$ colour-preserving automorphisms.
  Its rotations are positive. A reflection swaps $k$ disjoint edge pairs
  and is negative exactly when $k$ is odd.
- **C2.** An automorphism of the family permutes copies of equal size
  and chooses an independent internal symmetry per source copy. Its full
  stabiliser has order $\prod_{k=1}^d(2k)^{m_k}m_k!$.
- **C3.** The sign is a character. A negative fixer exists exactly when
  an odd half-length has positive multiplicity.
- **C4.** The sign is edge permutation parity. It is independent of slot
  choices and invariant under a simultaneous relabelling of both matchings.
  A matching isomorphism transports the full stabiliser bijectively.
- **C5.** The component labels are the reachability classes. If the
  multiplicities count a list of parts in $[1,d]$, the component
  half-lengths recover that list up to permutation.

## Counting rules

**⟨1⟩1. Justify the finite counting rules.**
[`Size`](../../lean/Canon/CycleSymmetry.lean#L220) means existence of a [`Bij`](../../lean/Canon/CycleSymmetry.lean#L21) to $\mathrm{Fin}(n)$. A
bijection transfers such a count by composition ([`Size.via`](../../lean/Canon/CycleSymmetry.lean#L231)).

> **⟨2⟩1.** The basic counts are the identity on $\mathrm{Fin}(n)$,
> Boolean bits ranked $0,1$, and the unique element of a singleton
> ([`Size.fin`](../../lean/Canon/CycleSymmetry.lean#L226), [`Size.bool`](../../lean/Canon/CycleSymmetry.lean#L228), [`Size.singleton`](../../lean/Canon/CycleSymmetry.lean#L235)).
>
> **⟨2⟩2.** Encode $(i,j)$ with bounds $(a,b)$ as
> $bi+j<ab$. Quotient and remainder by $b$ invert this operation.
> Existence of an input to the inverse implies $b>0$, so an empty
> factor is covered too ([`Size.grid`](../../lean/Canon/CycleSymmetry.lean#L238), [`Size.prod`](../../lean/Canon/CycleSymmetry.lean#L251)).
>
> **⟨2⟩3.** A dependent tuple over $d+1$ indices consists of its
> zeroth entry and a tuple over $d$ successors ([`Size.split`](../../lean/Canon/CycleSymmetry.lean#L260)).
> Induction using ⟨2⟩2 and the unique empty tuple gives the product
> of the entry counts ([`Size.pi`](../../lean/Canon/CycleSymmetry.lean#L267)). Equal factors give a power
> ([`Size.power`](../../lean/Canon/CycleSymmetry.lean#L278)).
>
> **⟨2⟩4.** For a permutation $p$ of $m+1$ indices record $p(0)$,
> then exchange that index with zero in the output. The resulting
> permutation fixes zero and restricts to the successors. Its inverse
> fixes zero as well, so removing zero gives a bijection on $m$
> indices ([`Bij.shrink`](../../lean/Canon/CycleSymmetry.lean#L326)). Extend by fixing zero and undo the exchange.
> The exchange is involutive by [`Bij.swap_swap`](../../lean/Canon/CycleSymmetry.lean#L306). Extension and restriction are inverse
> on permutations fixing zero ([`Bij.extend_shrink`](../../lean/Canon/CycleSymmetry.lean#L335), [`Bij.extend_inj`](../../lean/Canon/CycleSymmetry.lean#L341),
> [`Bij.permStep`](../../lean/Canon/CycleSymmetry.lean#L348)). The empty permutation is unique. By induction the
> count is $(m+1)m!$ at a successor ([`permutation_order`](../../lean/Canon/CycleSymmetry.lean#L367)). QED.

## One cycle

**⟨1⟩2. Show that H2 gives a connected pair of matchings.**

> **⟨2⟩1.** Each mate changes the bit. Applying it again restores both
> coordinates by cancellation of $+1$ and $-1$. This proves H1, including
> $k=1$ where both maps exchange the same two edges ([`matchings`](../../lean/Canon/CycleSymmetry.lean#L140)).
>
> **⟨2⟩2.** Following $L$ and then $R$ repeatedly from the base reaches
> $(n\bmod k,0)$ after $n$ such steps by induction ([`walk_base`](../../lean/Canon/CycleSymmetry.lean#L470)).
> Every residue occurs. One more $L$ reaches the other bit. Thus any
> predicate true at the base and closed under both mates holds on all
> edges ([`connected`](../../lean/Canon/CycleSymmetry.lean#L185)). QED.

**⟨1⟩3. Compute the full set of single-cycle symmetries.**

> **⟨2⟩1. Uniqueness.** Equality of two automorphisms at an edge implies
> equality at both mates by H1. Apply ⟨1⟩2 to this predicate and use
> function extensionality. A bijection's inverse is determined by its
> forward map ([`Bij.ext`](../../lean/Canon/CycleSymmetry.lean#L44), [`Auto.ext`](../../lean/Canon/CycleSymmetry.lean#L64), [`determined`](../../lean/Canon/CycleSymmetry.lean#L203)).
>
> **⟨2⟩2. Existence.** For base image $(a,c)$ use [`move`](../../lean/Canon/CycleSymmetry.lean#L146)
>
> $
> (i,b)\longmapsto
> \begin{cases}
> (a+i,b)&c=0,\\
> (a-i,1-b)&c=1.
> \end{cases}
> $
>
> Both maps give the stated base image ([`move_base`](../../lean/Canon/CycleSymmetry.lean#L149)). Both commute
> with $L$. For $R$, a translation preserves each displacement and a
> reflection negates it while reversing the bit. These are the four
> cases in [`move_right`](../../lean/Canon/CycleSymmetry.lean#L158), with [`move_left`](../../lean/Canon/CycleSymmetry.lean#L153) for $L$. The inverse
> translation subtracts $a$. Each reflection is its own inverse. The
> resulting automorphism is [`motion`](../../lean/Canon/CycleSymmetry.lean#L172).
>
> **⟨2⟩3. Count.** The two previous steps make base evaluation and
> construction inverse maps ([`cycleBij`](../../lean/Canon/CycleSymmetry.lean#L211)). The product count of
> ⟨1⟩1 gives $k\cdot 2=2k$ ([`cycle_order`](../../lean/Canon/CycleSymmetry.lean#L287)). QED.

**⟨1⟩4. Compute the sign and transposition structure.**

> **⟨2⟩1.** By ⟨1⟩3 the bit of every image is the source bit XOR the
> bit $c$ of the base image ([`reflection`](../../lean/Canon/CycleSymmetry.lean#L669), [`orientation`](../../lean/Canon/CycleSymmetry.lean#L674)). Thus
> [`cycleNegative`](../../lean/Canon/CycleSymmetry.lean#L672) is the XOR of $k$ copies of $c$. The recursion in
> [`xorFin_const`](../../lean/Canon/CycleSymmetry.lean#L645) gives $c\land(k\bmod 2=1)$, proving [`cycle_sign`](../../lean/Canon/CycleSymmetry.lean#L679)
> and [`cycle_negative_iff`](../../lean/Canon/CycleSymmetry.lean#L683). Under composition the two direction bits
> XOR, so the result is a character ([`cycle_character`](../../lean/Canon/CycleSymmetry.lean#L687)).
>
> **⟨2⟩2.** If $c=1$, the map $g$ is an involution by the formula in
> ⟨1⟩3 ([`reflection_involution`](../../lean/Canon/CycleSymmetry.lean#L693)). Each orbit has one
> edge of each bit. Pair $(i,0)$ with $g(i,0)$. For a true edge
> its unique false partner is its image under $g$. This gives a
> bijection intertwining the $k$ standard disjoint swaps and $g$
> ([`reflection_swaps`](../../lean/Canon/CycleSymmetry.lean#L706)). These swapped edges need not share a left
> endpoint. Together with ⟨1⟩3 this proves C1. QED.

## Component structure

**⟨1⟩5. Classify $m$ copies of size $k$.**

> **⟨2⟩1.** Fix a source copy $j$. Its image copy at the base is
> $\pi(j)$ ([`target`](../../lean/Canon/CycleSymmetry.lean#L383)). The image stays in that copy on following
> either mate, hence everywhere by ⟨1⟩2 ([`same_copy`](../../lean/Canon/CycleSymmetry.lean#L385)).
>
> **⟨2⟩2.** Target indices compose ([`target_mul`](../../lean/Canon/CycleSymmetry.lean#L397)). Applying the
> inverse automorphism yields the inverse target function, making
> $\pi$ a permutation ([`exchangeCopies`](../../lean/Canon/CycleSymmetry.lean#L401)). The second projection
> gives $v_j\in\mathrm{Aut}(E_k)$ with inverse obtained by restricting
> the inverse to $\pi(j)$ ([`internal`](../../lean/Canon/CycleSymmetry.lean#L411)).
>
> **⟨2⟩3.** Hence $g(j,p)=(\pi(j),v_j(p))$ ([`copies_apply`](../../lean/Canon/CycleSymmetry.lean#L425)).
> Conversely [`assemble`](../../lean/Canon/CycleSymmetry.lean#L438) implements this formula for arbitrary
> $\pi$ and $v_j$. Recover the source index using $\pi^{-1}$ and
> then apply its inverse motion. These constructions are inverse
> ([`copiesBij`](../../lean/Canon/CycleSymmetry.lean#L446)). For a following map $h$ with motions $w_j$, the
> composite motion at $j$ applies $v_j$ then $w_{\pi(j)}$
> ([`internal_mul`](../../lean/Canon/CycleSymmetry.lean#L429)). By ⟨1⟩3 and ⟨1⟩1 the count is $(2k)^m m!$
> ([`copies_order`](../../lean/Canon/CycleSymmetry.lean#L453)). QED.

**⟨1⟩6. Separate the different sizes.**

> **⟨2⟩1.** The normal family satisfies H1 by ⟨1⟩2 on its last
> coordinate ([`family_matchings`](../../lean/Canon/CycleSymmetry.lean#L503)). A two-step walk returns to its
> base after $n$ steps exactly when $k\mid n$ by ⟨1⟩2. Automorphisms
> commute with the walk by induction ([`Auto.map_walk`](../../lean/Canon/CycleSymmetry.lean#L464)). By ⟨1⟩3
> a motion takes the base to any edge. Its injectivity gives the same
> return test there ([`period`](../../lean/Canon/CycleSymmetry.lean#L480), [`family_period`](../../lean/Canon/CycleSymmetry.lean#L509)).
>
> **⟨2⟩2.** An automorphism preserves the return test in both directions
> by ⟨2⟩1 and injectivity. Substituting each of the two half-lengths for
> $n$ proves mutual divisibility and equality ([`same_size`](../../lean/Canon/CycleSymmetry.lean#L519)).
>
> **⟨2⟩3.** Restrict to each size by ⟨2⟩2. The inverse restricts there
> too ([`block`](../../lean/Canon/CycleSymmetry.lean#L540), [`family_apply`](../../lean/Canon/CycleSymmetry.lean#L562)). Restrictions compose pointwise
> ([`block_mul`](../../lean/Canon/CycleSymmetry.lean#L565)). Taking the disjoint union of arbitrary restrictions
> is an inverse construction ([`union`](../../lean/Canon/CycleSymmetry.lean#L574), [`block_union`](../../lean/Canon/CycleSymmetry.lean#L582), [`familyBij`](../../lean/Canon/CycleSymmetry.lean#L586)).
> Apply ⟨1⟩5 and [`Size.pi`](../../lean/Canon/CycleSymmetry.lean#L267) to obtain
>
> $
> |\mathrm{Aut}|=\prod_{k=1}^d(2k)^{m_k}m_k!
> $
>
> by [`family_order`](../../lean/Canon/CycleSymmetry.lean#L593). This proves C2, including every zero multiplicity
> and the empty product. QED.

**⟨1⟩7. Identify the reachability classes and their lengths.**

> **⟨2⟩1.** Reachability from $x$ means membership in every predicate
> containing $x$ and closed under $L,R$. The label $(i,j)$ is unchanged
> along both mates. Conversely, for $x=(i,j,p)$ use a motion sending
> the base to $p$. Pull a closed predicate back by that motion, use
> ⟨1⟩2 on the pullback, and evaluate it at the inverse image of the
> desired edge with label $(i,j)$.
> This proves [`family_reachable_iff`](../../lean/Canon/CycleSymmetry.lean#L1338).
>
> **⟨2⟩2.** Enumerate the copy indices of each size in a separate row.
> Entries in a row are distinct, and the size projection distinguishes
> rows ([`rows_nodup`](../../lean/Canon/CycleSymmetry.lean#L1127)). Consequently [`components`](../../lean/Canon/CycleSymmetry.lean#L1320) lists each
> [`Component`](../../lean/Canon/CycleSymmetry.lean#L1316) exactly once ([`components_nodup`](../../lean/Canon/CycleSymmetry.lean#L1323), [`components_mem`](../../lean/Canon/CycleSymmetry.lean#L1335)).
>
> **⟨2⟩3.** Suppose a list $p$ has positive entries bounded by $d$.
> Use [`multiplicity`](../../lean/Canon/CycleSymmetry.lean#L837) to set $m_k$ to the number of occurrences of $k$.
> Mapping the labels to half-lengths lists each $k$ from $1$ to $d$
> exactly $m_k$ times. More explicitly, replacing each entry $k$ in
> a list of sizes by $m_k$ copies multiplies its occurrence count by
> $m_k$, by induction on that list ([`replicate_count`](../../lean/Canon/CycleSymmetry.lean#L1364)). The range
> lists each permitted size once, and no part of $p$ lies outside it.
> Equality of all counts gives the permutation [`components_perm`](../../lean/Canon/CycleSymmetry.lean#L1375).
> This proves C5. QED.

## Negative fixers

**⟨1⟩8. Prove the character law on a family.**

> **⟨2⟩1.** [`xorList`](../../lean/Canon/CycleSymmetry.lean#L600) folds by XOR from zero. [`xorFin`](../../lean/Canon/CycleSymmetry.lean#L604) does so
> in finite index order. Swapping two neighbours preserves the fold
> by commutativity and associativity. Induction on a list permutation
> proves [`xor_perm`](../../lean/Canon/CycleSymmetry.lean#L606). Reindexing by a bijection of a finite range
> gives such a permutation ([`xorFin_perm`](../../lean/Canon/CycleSymmetry.lean#L622)). Induction on the range
> shows the fold of pointwise XOR is the XOR of folds ([`xorFin_xor`](../../lean/Canon/CycleSymmetry.lean#L634)).
>
> **⟨2⟩2.** [`copiesNegative`](../../lean/Canon/CycleSymmetry.lean#L725) XORs the signs of the internal motions.
> By ⟨1⟩5 and [`cycle_character`](../../lean/Canon/CycleSymmetry.lean#L687), the second factor's signs are read
> in the order $\pi(j)$. Remove that permutation using ⟨2⟩1 and
> distribute the fold ([`copies_character`](../../lean/Canon/CycleSymmetry.lean#L729)). In particular a pure
> copy exchange has no reversals ([`exchanges_positive`](../../lean/Canon/CycleSymmetry.lean#L741)).
>
> **⟨2⟩3.** [`familyNegative`](../../lean/Canon/CycleSymmetry.lean#L727) XORs the results over the sizes.
> Apply [`block_mul`](../../lean/Canon/CycleSymmetry.lean#L565), ⟨2⟩2 and [`xorFin_xor`](../../lean/Canon/CycleSymmetry.lean#L634) to prove
> [`family_character`](../../lean/Canon/CycleSymmetry.lean#L736). QED.

**⟨1⟩9. Detect an odd fixer.**

> **⟨2⟩1. Necessity.** A true XOR requires at least one true term,
> since a list of false bits has false XOR ([`xorFin_true`](../../lean/Canon/CycleSymmetry.lean#L746)). Apply
> this twice to ⟨1⟩8. By [`cycle_negative_iff`](../../lean/Canon/CycleSymmetry.lean#L683) the selected copy
> has odd half-length.
>
> **⟨2⟩2. Sufficiency.** Choose one copy at an occupied odd size.
> Reflect that copy and use the identity elsewhere. Steps ⟨1⟩5
> and ⟨1⟩6 permit these independent choices. Each fold with just
> one marked position returns its marked bit by induction on the
> range ([`xorFin_single`](../../lean/Canon/CycleSymmetry.lean#L657)). Thus [`copies_odd_iff`](../../lean/Canon/CycleSymmetry.lean#L753) and
> [`family_odd_iff`](../../lean/Canon/CycleSymmetry.lean#L770) follow, proving C3.
>
> **⟨2⟩3. Lists.** A positive occurrence count is equivalent to
> membership. For a list as in ⟨1⟩7, the negative-fixer test becomes
> existence of an odd entry ([`parts_odd_iff`](../../lean/Canon/CycleSymmetry.lean#L859)). Its negation is
> exactly the Boolean all-even filter ([`parts_survive_iff`](../../lean/Canon/CycleSymmetry.lean#L871)).
> Substituting the counts in ⟨1⟩6 gives [`parts_order`](../../lean/Canon/CycleSymmetry.lean#L839).
> [`parts_order_eq`](../../lean/Canon/CycleSymmetry.lean#L846) accepts a separately defined product with
> a factorial satisfying $f(0)=1$, $f(n+1)=(n+1)f(n)$. Induction
> identifies it with [`factorial`](../../lean/Canon/CycleSymmetry.lean#L291). In particular the product equality
> required here is supplied for partitions by
> [Partitions.stabilizerOrder_ofFn](../../lean/Canon/Partitions.lean#L252).
> QED.

## Edge parity and change of labels

**⟨1⟩10. Define edge parity without depending on the edge order.**

Let $X$ list all edges exactly once and let $r$ rank them injectively
by natural numbers. [`inversions`](../../lean/Canon/CycleSymmetry.lean#L896) computes $I_r(X)$, the XOR over
pairs of positions $u<v$ of the comparison $r(X_u)>r(X_v)$.
Define [`edgeParity`](../../lean/Canon/CycleSymmetry.lean#L900) by

$$
D_r(X,g)=I_r(gX)\oplus I_r(X).
$$

For increasing $X$ every head is smaller than the elements in its
tail. The second term is therefore zero by induction ([`xor_zero`](../../lean/Canon/CycleSymmetry.lean#L613),
[`edgeParity_sorted`](../../lean/Canon/CycleSymmetry.lean#L903)), giving ordinary inversion parity.

> **⟨2⟩1.** Swapping distinct neighbouring entries toggles $I_r$.
> The comparisons with the tail occur in the opposite order and
> exactly one of the two mutual comparisons holds ([`inv_swap`](../../lean/Canon/CycleSymmetry.lean#L921)).
> Thus $I_r(X)\oplus I_s(X)$ is unchanged by an adjacent swap for
> injective $r,s$. For a common head, its comparisons with a permuted
> tail have unchanged XOR by [`xor_perm`](../../lean/Canon/CycleSymmetry.lean#L606). These cases, reflexivity
> and transitivity prove invariance under any permutation ([`inv_perm`](../../lean/Canon/CycleSymmetry.lean#L934)).
>
> **⟨2⟩2.** Ranking a mapped list is ranking the source with a composite
> function ([`inversions_map`](../../lean/Canon/CycleSymmetry.lean#L915)). Use ⟨2⟩1 with $r\circ g$ and $r$
> to change the enumeration ([`edgeParity_perm`](../../lean/Canon/CycleSymmetry.lean#L950)). Since $g$ is a
> bijection, $gX$ is a permutation of $X$ ([`map_all`](../../lean/Canon/CycleSymmetry.lean#L955)). Apply
> ⟨2⟩1 to those two lists and ranks $r,s$, then rearrange the XORs
> to change the ranking ([`edgeParity_rank`](../../lean/Canon/CycleSymmetry.lean#L970)).
>
> **⟨2⟩3.** For $g$ followed by $h$, compute the second parity on
> $gX$ by ⟨2⟩2. The two occurrences of $I_r(gX)$ cancel. Hence
> [`edgeParity_mul`](../../lean/Canon/CycleSymmetry.lean#L963). QED.

**⟨1⟩11. Show that H4 computes edge parity.**

> **⟨2⟩1.** Let $T$ list the first slots once each and let $s$ be
> the slot bit. [`pack`](../../lean/Canon/CycleSymmetry.lean#L996) replaces each $x\in T$ by $x,Lx$.
> Every edge belongs to one such pair by $s(Lx)=1-s(x)$ and
> $L^2=1$. Distinct first slots give disjoint pairs, so this is a
> complete duplicate-free enumeration ([`LeftPairs.cover`](../../lean/Canon/CycleSymmetry.lean#L1011),
> [`LeftPairs.nodup`](../../lean/Canon/CycleSymmetry.lean#L1018)).
>
> **⟨2⟩2.** Put $u(x)=x$ for a first slot and $u(x)=Lx$ otherwise.
> Then $u(Lx)=u(x)$ and equal $u$ values imply equal or paired
> edges ([`LeftPairs.root_mate`](../../lean/Canon/CycleSymmetry.lean#L1046), [`LeftPairs.root_eq`](../../lean/Canon/CycleSymmetry.lean#L1049)). By ⟨1⟩10
> we may rank an edge by $2r(u(x))+s(x)$. This is injective because
> the low bit recovers $s$ and the remaining number determines $u$
> ([`LeftPairs.adjacent_inj`](../../lean/Canon/CycleSymmetry.lean#L1060)).
>
> **⟨2⟩3.** In this rank any edge outside a given pair lies either
> above both members or below both. Its two comparisons cancel
> ([`LeftPairs.no_cross`](../../lean/Canon/CycleSymmetry.lean#L1072)). Induct on a list of distinct packed
> pairs, in either orientation. Only the comparison within each
> pair contributes, precisely its leading bit ([`LeftPairs.inv_pack`](../../lean/Canon/CycleSymmetry.lean#L1090)).
>
> **⟨2⟩4.** For a bijection $g$ commuting with $L$, mapping a packed
> list gives the packed list of images. By ⟨2⟩1 and ⟨2⟩3 the
> source inversion parity is zero and the image parity is the XOR
> of $s(gx)$ over $x\in T$. This proves [`LeftPairs.parity`](../../lean/Canon/CycleSymmetry.lean#L1106).
> A rank exists by taking indices in the packed enumeration
> ([`exists_rank`](../../lean/Canon/CycleSymmetry.lean#L1260)). The character law for arbitrary left-pair
> symmetries follows from ⟨1⟩10 ([`LeftPairs.negative_mul`](../../lean/Canon/CycleSymmetry.lean#L1271)).
>
> **⟨2⟩5.** For [`portPairs`](../../lean/Canon/CycleSymmetry.lean#L1234) this XOR is [`port_negative`](../../lean/Canon/CycleSymmetry.lean#L1247), giving
> [`cycle_parity`](../../lean/Canon/CycleSymmetry.lean#L1251) on one cycle. In [`familyPairs`](../../lean/Canon/CycleSymmetry.lean#L1176) list the false
> slots by size, copy and pair. The rows are disjoint by their
> projections ([`rows_nodup`](../../lean/Canon/CycleSymmetry.lean#L1127), [`copyRoots_nodup`](../../lean/Canon/CycleSymmetry.lean#L1161)), and every
> false slot occurs ([`copyRoots_mem`](../../lean/Canon/CycleSymmetry.lean#L1156)). The XOR of concatenated
> rows equals the XOR of row folds by [`xor_append`](../../lean/Canon/CycleSymmetry.lean#L1135) and [`xor_rows`](../../lean/Canon/CycleSymmetry.lean#L1141).
> Thus this XOR equals [`familyNegative`](../../lean/Canon/CycleSymmetry.lean#L727) by [`family_reversals`](../../lean/Canon/CycleSymmetry.lean#L1201).
> Apply ⟨2⟩4 and ⟨1⟩10 to conclude [`family_parity`](../../lean/Canon/CycleSymmetry.lean#L1216). QED.

**⟨1⟩12. Transport across an isomorphism.**

> **⟨2⟩1.** Given a bijection $e$ with $e(Lx)=L'(ex)$ and
> $e(Rx)=R'(ex)$, its inverse satisfies the reverse equations
> ([`inv_intertwine`](../../lean/Canon/CycleSymmetry.lean#L798)). Transport $g$ by applying $e^{-1}$, then
> $g$, then $e$ ([`Auto.transport`](../../lean/Canon/CycleSymmetry.lean#L804)). Both commuting equations
> follow by substitution. Transport along the inverse undoes this
> construction ([`autoBij`](../../lean/Canon/CycleSymmetry.lean#L814)). The image of $ex$ is $e(gx)$
> ([`autoBij_apply`](../../lean/Canon/CycleSymmetry.lean#L829)).
>
> **⟨2⟩2.** A rank on the new edges pulls back along $e$. On the
> image enumeration the comparisons agree by ⟨2⟩1
> ([`edgeParity_transport`](../../lean/Canon/CycleSymmetry.lean#L977)). Change enumeration by ⟨1⟩10 and
> express both signs by ⟨1⟩11. The result is independent of which
> slot was chosen first in either system ([`LeftPairs.negative_transport`](../../lean/Canon/CycleSymmetry.lean#L1282)).
> This proves C4.
>
> **⟨2⟩3.** When the target is the family of H3, use ⟨2⟩1 and
> [`Size.via`](../../lean/Canon/CycleSymmetry.lean#L231) to transfer C2. Use ⟨2⟩2 in both directions to transfer
> C3 ([`transported_odd_iff`](../../lean/Canon/CycleSymmetry.lean#L1298)). QED.

## Termination, checks and scope

Walks and finite folds recurse on a natural number or list. Inversion
parity removes one head per recursive call. The other constructions
compose total maps. Counts witness bijections and require no search
over the automorphism group. These theorems have no fuel or incomplete
answer case.

The kernel checks [`short_cycles`](../../lean/Canon/CycleSymmetry.lean#L1404) and [`twenty_port_examples`](../../lean/Canon/CycleSymmetry.lean#L1414) exercise
the double edge, the length-four cycle, both signs at half-length three,
a single reflection versus two on two copies of half-length five, and
a reflection at half-length ten. [`reject_broken_matching`](../../lean/Canon/CycleSymmetry.lean#L1424) witnesses
failure of right-mate preservation after exchanging just one left pair
on the four-edge cycle.

This module starts with normalised cycles. For a raw wiring,
[Paired.family_iso](../../lean/Canon/Paired.lean#L80) supplies the
matching isomorphism for ⟨1⟩12 and
[Wiring.stabiliserBij](../../lean/Canon/Wiring.lean#L146) identifies
the two-colour automorphisms with the wiring stabiliser.
[Paired.paired_blocks_exact](../../lean/Canon/Paired.lean#L115)
combines those results with the order and sign formulas above.

Double-coset enumeration and the orbit-size sum are outside this module.
These proofs do not check a certificate format or establish correspondence
with a Rust implementation.
