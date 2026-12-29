# Reconstructing an unmarked contraction

Why does a cut require two orbit calculations? A symmetry can exchange
occurrences across the cut. For two equal symmetric matrices, the
two-edge cycle has four symmetries. Fix which matrix is on the left and
only two remain. The discarded factor of two is an orbit of markings.

[Implementation](../../src/wick.rs) ·
[Lean theorems](../../lean/Canon/Wick.lean) ·
[Direct tests](../../tests/wick.rs)

## Setting

**H1.** A type $a$ has an involutive dual $a^*$. A wiring on a set $P$ of
ports sends $p$ either to an exposed leg of its own type or to a different
port of dual type. Internal partners point back to each other. Leg names
have been forgotten. A product specifies ordered occurrences, their slots,
which occurrences can be exchanged, and the signed local moves. All moves
respect types.

**H2.** Write $H$ for the finite group of permitted moves. It acts on the
right on wirings $X$ and on markings $Y$. A marking specifies the left
occurrences at each kind. Take one prescribed marking $y$ and consider
its orbit. Write $H_x,H_y$ for the two stabilisers, and $H_{x,y}$ for their
intersection. An element acting trivially on both sets may still carry a
sign.

**Claim.** Enumerating marked gluings and then canonicalising without the
marking yields all permitted wirings up to symmetry. The algorithm retains
every inequivalent marking of each result. Both the marked and the
unmarked counts include vanishing orbits.

## Proof

**⟨1⟩1. A fixed split loses no wiring data.**

> **⟨2⟩1.** For $P=L\sqcup R$, leave the internal partners of each
> side unchanged. Keep all existing legs. Replace a crossing wire by two
> legs, each with the type of its own endpoint, and record their match.
> The partner law on the whole gives both directions of this partial
> bijection. Its pairs are dual. In Lean these are `Valid.first_ok`,
> `Valid.second_ok`, `splitAt` and `split_typed`.
>
> **⟨2⟩2.** Conversely replace the selected legs by crossing wires.
> The inverse direction uses $(a^*)^*=a$. The four endpoint cases are
> `left_wire`, `right_wire`, `cross_wire` and `reverse_wire`. They prove
> validity (`glue_ok`). Inspecting each port recovers the original
> wiring (`glue_split`), or both pieces and both partner maps
> (`split_glue`). QED.

**⟨1⟩2. At a single occurrence it suffices to add one pair per orbit.**

> **⟨2⟩1.** Delete an arbitrary internal wire of a nonempty matching.
> This gives a smaller wiring with two exposed compatible legs. Induct
> on the number of internal wires, starting with the unique all-open
> wiring. Move the smaller wiring $x$ to its stored representative $c$
> by $t$. The deleted pair $b$ moves to a legal pair $b^t$ on $c$.
>
> **⟨2⟩2.** Choose $k\in H_c$ carrying $b^t$ to a retained extension
> $d$. Closing a pair changes just its two entries, so it commutes with
> relabelling. The product $tk$ therefore carries the desired wiring
> to the result of closing $d$ on $c$ (`augment`). Recompute the full
> group for the next step. A symmetry can exchange the new wire with
> an old one. QED.

**⟨1⟩3. Two child catalogues suffice for every marked product.**

> **⟨2⟩1.** By ⟨1⟩1 any result at the prescribed split yields two child
> wirings. Induct on the number of occurrences, using ⟨1⟩2 at leaves and
> one empty wiring for the unit. Move both children to canonical form
> and carry the exposed pairs along. Their number is forced by
> $2s=l+r-b$, with child arities $l,r$ and requested output arity $b$.
>
> **⟨2⟩2.** For a fixed pair of children, remaining choices differ by
> their boundary groups. Use [the gluing theorem](open.md)
> (`Open.cut_symmetry_iff`, `Open.typed_gluings_exhaust`). Each matching
> class contributes one marked class. The kernels are retained when
> lifting the stabiliser. Conversely, cutting a side-preserving arrow
> restricts it to the two children with compatible boundary maps.
> Distinct child classes or distinct matching classes cannot coalesce at
> fixed split.
>
> **⟨2⟩3.** If the two child orbits have $d_L,d_R$ labelled wirings,
> and the matching class has $q$ members, this marked orbit has
> $\ell=d_Ld_Rq$ labelled wirings. For each child pair, transport gives
> a bijection on its $q$ choices, independent in cardinality of the
> chosen paths. External ports of the same type carry no names.
> If an analysis temporarily names $b_a$ legs of type $a$, every
> unnamed wiring has precisely $\prod_a b_a!$ namings. QED.

**⟨1⟩4. Normalisation retains the arrows as well as the classes.**

> **⟨2⟩1.** Let $x^t=c=(x')^u$. A move $g:x\to x'$ preserving $y$
> gives $t^{-1}gu\in H_c$ carrying $y^t$ to $y^u$. Its inverse
> construction sends $k$ to $tku^{-1}$. These are inverse assignments.
> They preserve composition since the middle paths cancel. See
> `move_cut`, `same_cut` and
> [`Skeleton.normalise_mul`](skeleton.md). At $x=x'$ with the same
> $t$, this is conjugation, which also preserves every sign character.
>
> **⟨2⟩2.** Every possible marking $z=y^t$ of $c$ comes from
> $x=c^{t^{-1}}$ at the original split (`restore`).
> Thus the marking classes of $c$ are exactly the records merged into
> $c$ by forgetting the split. QED.

**⟨1⟩5. Count both projections of an orbit of marked wirings.** Write
$d=|x^H|$, $m=|y^H|$, $p=|y^{H_x}|$, $\ell=|x^{H_y}|$.

> **⟨2⟩1.** Twice applying orbit–stabiliser gives
> $$d\,p\,|H_{x,y}|=|H|=m\,\ell\,|H_{x,y}|.$$
> The intersection contains the identity. Cancelling its order gives
> $dp=m\ell$ (`double_count`). The Lean proof constructs a finite
> enumeration of the intersection and uses transversals. It does not
> require faithfulness.
>
> **⟨2⟩2.** The possible markings form one orbit. At exchangeable
> kind $a$ choose $l_a$ out of $n_a$ occurrences. Distinct occurrences
> are fixed. Hence $m=\prod_a\binom{n_a}{l_a}$ over exchangeable kinds.
> The disjoint placement orbits of ⟨1⟩4 sum to $m$. Conversely, for a
> proposed disjoint list with verified paths and placement sizes, this
> sum implies coverage (`placements_cover`). Summing ⟨2⟩1 gives
> $\sum\ell=d$. These three equalities are checked for every merged
> class in release builds. QED.

**⟨1⟩6. Signs do not prune the count.** The kernel of the action on
the *remaining* legs determines vanishing. A negative element there
fixes every labelling. A sign on a nontrivial leg permutation can
instead record an alternating tensor. Use [the boundary theorem](open.md).
The algorithm keeps both sorts of class and tests the resulting kernel
at every stage. This proves the claim. QED.

## Scope of the formal result

The Lean file proves the decomposition laws, equivariant augmentation
lemma, arrow correspondence and cardinality and coverage theorems.
`augment` assumes equivariance and an orbit transversal. The induction
over the Rust cache, its factor selection, the correspondence of its
integer arrays with typed functions, the binomial placement formula and
the implementation of pair closure are justified above and exercised by
tests. The in-memory catalogue is not itself a Lean certificate. In
particular, arithmetic checks alone would not exclude duplicated
representatives replacing a missing orbit of the same size.

