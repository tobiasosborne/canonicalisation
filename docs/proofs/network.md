# Signed port moves on mate words

**Module** [Canon.Network](../../lean/Canon/Network.lean)

The reduction starts with numbered ports and a list of permitted signed
moves. Its main result, [`transport_iff`](../../lean/Canon/Network.lean#L515),
identifies **each** allowed signed transport with a path of the original
generator indices. Taking the target equal to the input gives the same
statement for automorphisms.

## Assumptions and goals

**H1.** Fix a common layout with ports $P=[0,n)$ and external names
$j\in[0,f)$, encoded by $n+j$. A [`WellFormed`](../../lean/Canon/Network.lean#L17)
word $x$ has length $n$ and entries below $n+f$. If $x[i]=k<n$, then
$i\ne k$ and $x[k]=i$. For each $j<f$ there is exactly one $i$ with
$x[i]=n+j$. A loop at a vertex uses two distinct ports. Each of several
parallel wires has its own pair of ports.

**H2.** Fix an ordered list $S$ of [`Move`](../../lean/Canon/Network.lean#L24)
values. A move consists of a pushforward permutation $g$ on $P$ and a
sign bit $e_g$. Write $\bar g$ for its extension fixing every natural
number at least $n$. The allowed group $H$ is
[`Schreier.Generated`](../../lean/Canon/Schreier.lean#L28) for this list,
including inverses. Products act in written order. The list can be empty,
contain repeated entries or generate a proper subgroup. In particular
there is no assumption of full local permutation symmetry.

**H3.** For conclusions about an answer, require [`verify`](../../lean/Canon/Verify.lean#L25)
to accept the certificate against [`problem f x S`](../../lean/Canon/Network.lean#L372).
The caller establishes H1 separately. The executable `checkWellFormed`
below suffices. Generic word validation alone allows non-matchings.

**Prove**

1. The compiled problem passes validation. Its generators preserve H1,
   move both endpoints of every internal wire, fix external names and
   carry exactly their declared signs.
2. Indexed paths and elements of $H$ preserve and reflect signed transport.
   This includes distinct elements with identical effects on $x$.
3. Under H3, the least word, signs, equivalence and odd-fixer criterion
   agree with the network action. A checked **unsigned** orbit tree also
   yields generators for the full stabiliser inside $H$.

## 1. Matching and compilation

**⟨1⟩1. Check H1** ([`checkWellFormed_iff`](../../lean/Canon/Network.lean#L51)).

> **⟨2⟩1.** All $f$ distinct names occur in $x$. The list
> $[n,\ldots,n+f-1]$ is therefore a duplicate-free subcollection of $x$.
> Its length gives $f\le n$
> ([`WellFormed.external_bound`](../../lean/Canon/Network.lean#L36)).
>
> **⟨2⟩2.** [`checkWellFormed`](../../lean/Canon/Network.lean#L45)
> first checks length and alphabet by [`validInput_iff`](../../lean/Canon/Action.lean#L53)
> with an empty generator list. It tests the bound from ⟨2⟩1, reciprocity
> and distinctness at every internal entry, then existence and uniqueness
> of a port for each name. All quantifiers have finite bounds.
>
> **⟨2⟩3.** An optional lookup returning a value supplies an in-bounds
> index by `List.getElem?_eq_some_iff`. Conversely each in-bounds index
> returns its entry. Thus the bounded tests imply the unbounded lookup
> implications of H1, and H1 implies every test including the bound.

**⟨1⟩2. Construct and compose moves.**

> **⟨2⟩1.** [`Move.ofTable`](../../lean/Canon/Network.lean#L80)
> takes a forward list proved to be a permutation of `List.range n`.
> Each port occurs once, so looking up its first index inverts the table
> in both directions. Outside $P$ both functions are the identity.
>
> **⟨2⟩2.** For every move the inverse laws give
> [injectivity](../../lean/Canon/Network.lean#L104). The inverse fixes
> every number at least $n$ by [`pull_fixed`](../../lean/Canon/Network.lean#L107).
> For $k\ge n$, $\bar g(i)<k$ iff $i<k$. If either side fails, the
> corresponding value is fixed by the forward map or its inverse
> ([`push_lt`](../../lean/Canon/Network.lean#L110)).
>
> **⟨2⟩3.** Equality of pushforwards and bits determines the inverse
> and hence the move ([`Move.ext`](../../lean/Canon/Network.lean#L124)).
> Compose $g$ followed by $h$ as $\bar h\circ\bar g$, compose the inverses
> in reverse order and XOR the bits. Inversion preserves the bit.
> Function composition, the inverse laws and the Boolean identities
> give the [group laws](../../lean/Canon/Network.lean#L149).

**⟨1⟩3. Validate [`Move.compile`](../../lean/Canon/Network.lean#L172).**
The position table lists $g^{-1}$ on $P$. The label table lists
$\bar g$ on $[0,n+f)$. The negative field is $e_g$.

> **⟨2⟩1.** Mapping $\bar g$ over `List.range k` for $k\ge n$ gives
> distinct entries by ⟨1⟩2. All entries lie below $k$ and every $a<k$
> occurs at its inverse image. The two duplicate-free lists therefore
> permute one another ([`table_perm`](../../lean/Canon/Network.lean#L159)).
>
> **⟨2⟩2.** Apply ⟨2⟩1 to the inverse with $k=n$ and to the forward
> map with $k=n+f$ ([`compile_valid`](../../lean/Canon/Network.lean#L177)).
> Together with H1 this proves [`problem_valid`](../../lean/Canon/Network.lean#L375)
> and [`validInput_compile`](../../lean/Canon/Network.lean#L382).
> Construction traverses finite ranges and the finite list $S$.
>
> **⟨2⟩3.** For an input table the labels are exactly that table followed
> by the $f$ external labels in order
> ([`ofTable_labels`](../../lean/Canon/Network.lean#L202)). Equality of
> compilations recovers all port images and the bit, hence the move by
> ⟨1⟩2 ([`compile_injective`](../../lean/Canon/Network.lean#L180)).

## 2. Incidences and one step

**⟨1⟩4. Characterise a wiring map.**
[`Move.Maps`](../../lean/Canon/Network.lean#L215) means that for all
naturals $i,a$,

$$
 y[\bar g(i)] = \bar g(a) \quad\Longleftrightarrow\quad x[i]=a.
$$

Here an equality to an entry is false at an absent index.

> **⟨2⟩1.** [`Linked`](../../lean/Canon/Network.lean#L70) tests both
> directions of an unordered wire. For an internal target, one direction
> implies the other by H1 ([`WellFormed.linked_iff`](../../lean/Canon/Network.lean#L72)).
>
> **⟨2⟩2.** For two well-formed words the displayed predicate is
> equivalent to preserving and reflecting every unordered wire and
> each attachment to the *same* external name
> ([`maps_iff_wires`](../../lean/Canon/Network.lean#L219)).
> Forward, apply the predicate twice for a wire and use $\bar g(n+j)=n+j$
> for an attachment. Conversely split on $a<n$. Use ⟨2⟩1 and `push_lt`
> in the internal case. Otherwise write $a=n+j$ and apply the attachment
> equivalence.
>
> **⟨2⟩3.** [`Transports`](../../lean/Canon/Network.lean#L237) adds
> $b'=b\oplus e_g$. The target is unique. Test each possible target
> entry at the inverse images of its position and label, then use list
> extensionality and equality of bits
> ([`Transports.unique`](../../lean/Canon/Network.lean#L252)).
> Applying ⟨2⟩2 to the identity now shows that equal incidence data
> determine equal words ([`WellFormed.ext`](../../lean/Canon/Network.lean#L361)).

**⟨1⟩5. Evaluate the checker step.** Let $(y,b')$ be
[`Generator.step`](../../lean/Canon/Action.lean#L15) on $(x,b)$.
Assume only length and alphabet for this step.

> **⟨2⟩1.** For $i<n$, the [position](../../lean/Canon/Network.lean#L189)
> at $g(i)$ is $i$, and the [label](../../lean/Canon/Network.lean#L194)
> at $x[i]$ is $\bar g(x[i])$. Both lookups succeed. At an
> [external label](../../lean/Canon/Network.lean#L198) the lookup returns
> that very label. Thus [`step_getElem`](../../lean/Canon/Network.lean#L281)
> gives $y[g(i)]=\bar g(x[i])$. For $i\ge n$ both optional lookups
> are absent by ⟨1⟩2 and the [output length](../../lean/Canon/Action.lean#L69)
> ([`step_lookup`](../../lean/Canon/Network.lean#L269)).
>
> **⟨2⟩2.** Injectivity of $\bar g$ gives the converse entry implication.
> The checker XORs $e_g$ by [`step_sign`](../../lean/Canon/Action.lean#L58).
> This proves [`step_transports`](../../lean/Canon/Network.lean#L289).
> By uniqueness in ⟨1⟩4, a proposed target equals this step iff it
> satisfies `Transports` ([`step_iff`](../../lean/Canon/Network.lean#L299)).

**⟨1⟩6. Preserve H1 and prove the action laws.**

> **⟨2⟩1.** By ⟨1⟩5 and [`step_valid`](../../lean/Canon/Action.lean#L97)
> the target has valid length and alphabet. Pull any internal incidence
> back along $g^{-1}$, use H1 for distinctness and the reciprocal entry,
> then push both forward. Each name attached at $i$ occurs at $g(i)$
> by [`Transports.external_iff`](../../lean/Canon/Network.lean#L246).
> Any second occurrence pulls back to $i$ by uniqueness. This proves
> [`Transports.wellFormed`](../../lean/Canon/Network.lean#L303) and
> [`step_wellFormed`](../../lean/Canon/Network.lean#L324).
>
> **⟨2⟩2.** Identity preserves each lookup. Compose two incidence
> equivalences at the intermediate position and label, and associate
> XOR ([`Transports.refl`](../../lean/Canon/Network.lean#L258),
> [`Transports.mul`](../../lean/Canon/Network.lean#L261)).
> Uniqueness gives [`step_one`](../../lean/Canon/Network.lean#L328)
> and [`step_mul`](../../lean/Canon/Network.lean#L331).
>
> **⟨2⟩3.** Project away the state bit. The word component is independent
> of that bit, so ⟨2⟩1–2 give a [right action](../../lean/Canon/Network.lean#L337)
> on well-formed words. By ⟨1⟩5 its equality test is precisely `Maps`
> ([`act_iff`](../../lean/Canon/Network.lean#L345)). The group elements
> still carry their signs.

## 3. Paths and the prescribed subgroup

**⟨1⟩7. Preserve the actual indices** ([`walk_eq`](../../lean/Canon/Network.lean#L388)).
For a path $w$, let $E(w)$ denote [`evalWord`](../../lean/Canon/Schreier.lean#L174)
on $S$ itself. Compare it with [`walk`](../../lean/Canon/Answer.lean#L13)
on the compiled steps, starting at any valid signed word $s$.

> **⟨2⟩1.** Induct on $w$. The empty path has product $1$ and returns
> $s$ by ⟨1⟩6. For a head index, mapping `compile` and `Generator.step`
> over $S$ preserves that index. If the lookup fails, both evaluations
> fail. Otherwise apply the inductive statement to the shorter tail at
> the valid successor. A failed tail propagates. On success, `step_mul`
> gives exactly the step for the product in written order.
>
> **⟨2⟩2.** By [`walk_iff`](../../lean/Canon/Answer.lean#L26) and ⟨1⟩5,
> `Follows` holds for $s,w,t$ iff $E(w)$ returns some $g$ transporting
> $s$ to $t$ ([`follows_iff`](../../lean/Canon/Network.lean#L408)).
> Existentially quantify $w$ using
> [`follows_of_reach`](../../lean/Canon/Existence.lean#L119) and
> [`Follows.reachable`](../../lean/Canon/Answer.lean#L45) to obtain
> [`reach_iff_path`](../../lean/Canon/Network.lean#L414).

**⟨1⟩8. Prove signed orbit equality** ([`reach_iff`](../../lean/Canon/Network.lean#L457)).

> **⟨2⟩1. Soundness.** Every successful $E(w)$ belongs to $H$ by
> [`evalWord_generated`](../../lean/Canon/Schreier.lean#L181).
> Apply ⟨1⟩7.
>
> **⟨2⟩2. Return paths.** For a path starting at $(u,b)$, XOR $b$
> into the whole path by [`Reach.twisted`](../../lean/Canon/Signed.lean#L89).
> It now starts at $(u,0)$. By `problem_valid` and
> [`verify_exists`](../../lean/Canon/Existence.lean#L170) that problem
> has an accepted certificate. Apply
> [`Verified.returnPath`](../../lean/Canon/Signed.lean#L80) and XOR $b$
> back. This reverses reachability using only $S$
> ([`reverse_reach`](../../lean/Canon/Network.lean#L422)).
> The existence proof uses a [finite cover](../../lean/Canon/Existence.lean#L36)
> of $2(n+f)^n$ states.
>
> **⟨2⟩3. Completeness.** Induct on the expression for $g\in H$ at
> any valid starting state $s$
> ([`generated_reachable`](../../lean/Canon/Network.lean#L435)).
> Identity uses the empty path. A listed move uses its own edge.
> Products concatenate by [`Reach.chain`](../../lean/Canon/Signed.lean#L13)
> and ⟨1⟩6. For $g^{-1}$ apply the inductive statement for $g$ starting
> at $s^{g^{-1}}$. The endpoint is $s$ by the action laws. Reverse
> this path by ⟨2⟩2. Finally use `step_iff` to identify the target.
>
> **⟨2⟩4.** Starting at $(x,0)$, [`transports_iff`](../../lean/Canon/Network.lean#L241)
> identifies the final bit with the move's bit, so
> [`orbit_iff`](../../lean/Canon/Network.lean#L468) gives
>
> $$
> (x,0)\leadsto(y,b)
> \quad\Longleftrightarrow\quad
> \exists g\in H,\quad g\ \text{maps }x\text{ to }y\ \land\ e_g=b.
> $$
>
> By ⟨1⟩6 all such $y$ satisfy H1
> ([`reachable_wellFormed`](../../lean/Canon/Network.lean#L474)).

**⟨1⟩9. Recover the very same group element**
([`generated_iff_path`](../../lean/Canon/Network.lean#L483)).
An endpoint on $x$ may fail to distinguish two moves.

> **⟨2⟩1.** For the proof only, give port $i$ its own name $n+i$.
> This auxiliary word is valid with $f=n$ and has distinct entries.
> For $g\in H$, ⟨1⟩8 produces a forward path to its signed image on
> this word. By ⟨1⟩7 the path evaluates to some $h$ with that image.
>
> **⟨2⟩2.** Equality of final bits gives $e_h=e_g$. Name $n+i$ occurs
> at $h(i)$. Pulling it back by $g$ places it at $g^{-1}(h(i))$ in the
> original word. Its unique occurrence was at $i$, so $h(i)=g(i)$.
> Both extensions fix the remaining naturals. By `Move.ext`, $h=g$.
> The converse follows from `evalWord_generated`.
>
> **⟨2⟩3. QED for transports.** Return to the original $f,x$.
> For **fixed** $g,y,b$, there exists a forward path evaluating to $g$
> and ending at $(y,b)$ iff $g\in H$, $g$ maps $x$ to $y$, and $e_g=b$.
> Combine ⟨2⟩2 with `follows_iff` in both directions. Determinism of
> evaluation identifies the two products
> ([`transport_iff`](../../lean/Canon/Network.lean#L515)).

## 4. Certificates and automorphisms

**⟨1⟩10. Interpret an accepted certificate under H3.**

> **⟨2⟩1.** [`verify_iff`](../../lean/Canon/Verify.lean#L39) supplies
> the checked paths and the canonical answer. Interpret each supplied
> index list by ⟨1⟩7. The image is [attained](../../lean/Canon/Answer.lean#L123)
> and therefore well formed by ⟨1⟩8. Substitute `orbit_iff` in the
> minimum and sign conditions. The image is least among all matching
> words attainable under $H$, and its allowed bits are exactly the
> transport signs ([`answer_exact`](../../lean/Canon/Network.lean#L531)).
>
> **⟨2⟩2.** For two accepted problems with the same layout, external
> names and list $S$, the compiled generators agree. Substitute ⟨1⟩8
> into [`Verified.same_image_iff`](../../lean/Canon/Signed.lean#L130)
> and quantify out the bit. The images agree iff an element of $H$
> maps one wiring to the other
> ([`same_image_iff`](../../lean/Canon/Network.lean#L543)).
>
> **⟨2⟩3.** Apply [`Verified.zero_iff`](../../lean/Canon/Signed.lean#L151)
> and ⟨1⟩8 with $y=x$ and $b=1$. The answer is zero iff $H$ contains
> a negative automorphism ([`zero_iff`](../../lean/Canon/Network.lean#L554)).

**⟨1⟩11. Recover stabiliser generators**
([`automorphisms_exact`](../../lean/Canon/Network.lean#L561)).
Assume separately that [`Schreier.fromTree`](../../lean/Canon/Schreier.lean#L331)
succeeds on the **unsigned** action of ⟨1⟩6. Its tree deduplicates words,
whereas the tree in H3 deduplicates word and bit together.
By [`fromTree_exact`](../../lean/Canon/Schreier.lean#L340) the output
generates exactly those elements of $H$ fixing the word.
[`Move.fixes_iff`](../../lean/Canon/Network.lean#L355) and ⟨1⟩4 identify
these with the signed automorphisms of its incidence data. See the
[Schreier proof](schreier.md) for termination and coverage. **QED.**

## Kernel-checked examples

Run `lake build Canon.Network` from `lean/`.

1. [`matching_checks`](../../lean/Canon/Network.lean#L569) accepts the
   empty matching and a pair with a named leg. It rejects a self-mate,
   broken reciprocity, repeated or missing names and a name with no port.
   [`odd_empty`](../../lean/Canon/Network.lean#L602) verifies two signs on
   the empty word under a negative identity.
2. [`cycle_checked`](../../lean/Canon/Network.lean#L580) applies the
   pushforward $[1,2,0,3]$ to $[5,4,3,2]$. It checks the inverse positions,
   the fixed final two labels and the accepted image $[3,5,4,0]$.
   Deleting the last discovery breaks closure. Index $1$ is out of bounds.
   [`rotations_only`](../../lean/Canon/Network.lean#L591) checks all three
   states by [`checkOrbit_exact`](../../lean/Canon/Orbit.lean#L157) and uses
   ⟨1⟩8 to exclude $[4,5,3,2]$, which a larger local group could reach.
3. [`identical_vectors`](../../lean/Canon/Network.lean#L612) verifies
   opposite transports for the $A_{ij}v^iv^j$ layout. The negative slot
   swap followed by the positive vector exchange fixes the word.
   [`distinct_factors`](../../lean/Canon/Network.lean#L619) checks a
   crossed contraction of two distinct antisymmetric factors. Either
   negative swap reaches the minimum, with no positive transport.
4. [`parallel_tree`](../../lean/Canon/Network.lean#L636) checks two
   three-port vertices with distinct named legs. Each vertex allows
   the swap of its two internal ports. The unsigned tree has one discovery
   edge, and its four Schreier corrections alternate between identity and
   simultaneous exchange. These two moves are distinct.
   [`parallel_exact`](../../lean/Canon/Network.lean#L643) applies ⟨1⟩11 and
   checks closure under products and inverses by cases. Both moves occur,
   so the stabiliser has exactly two elements.

## Scope of the reduction

The theorem starts **after** numbering the ports and choosing $S$.
For the [network frontend](../networks.md), separate obligations include
validating the factor layout, proving that local slot maps and exchanges
generate the intended typed subgroup, checking contraction compatibility
and justifying the physical signs. The proof covers signed port permutations.
Distinct operations inducing the same permutation and bit, such as some
exchanges of nullary factors, require extra data to count separately.

The results concern the Lean definitions. Correspondence with the Rust
implementation, tensor identities involving sums, and a physical
normalisation of diagram weights remain separate. Interpreting an odd
fixer as vanishing requires the compatibility and cancellation hypotheses
of [`Verified.zero_value`](../../lean/Canon/Signed.lean#L164).
