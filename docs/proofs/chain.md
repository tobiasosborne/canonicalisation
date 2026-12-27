# Membership and order from a stabiliser chain

**Theorem** [`Canon.Chain.chain_exact`](../../lean/Canon/Chain.lean#L288).
Given a valid chain for $H$, sifting decides membership of any ambient
group element. Multiplying the lengths of its representative lists gives
the exact order of $H$. Neither computation enumerates $H$.

## Hypotheses

**Assume** a [group and right action](composition.md#hypotheses-and-claims)
on points $X$. Write $G$ for the ambient group. Products act in written
order, so $(x^g)^h=x^{gh}$. Let $H\subseteq G$ contain $1$ and be closed
under multiplication and inversion
([`IsSubgroup`](../../lean/Canon/Chain.lean#L21)). Sifting requires decidable
equality on $G$ and $X$. The counting proof needs neither. We assume no
cardinality for $G$ or $H$ and no decision procedure for membership in $H$.

**Given** a list $C$ of [levels](../../lean/Canon/Chain.lean#L42)
$(b_i,R_i)$, each a base point and a finite list of group elements.
Set $H_0=H$ and define the [full stabiliser](../../lean/Canon/Chain.lean#L26)

$$
H_{i+1}=(H_i)_{b_i}=\{h\in H_i\mid b_i^h=b_i\}.
$$

**Assume** [`Valid`](../../lean/Canon/Chain.lean#L56). At each level
[`Transversal`](../../lean/Canon/Chain.lean#L50) requires T1–T3. The empty
suffix requires T4.

- **T1.** Every $r\in R_i$ belongs to $H_i$.
- **T2.** The list of images $[b_i^r\mid r\in R_i]$ has no repetitions.
- **T3.** For every $g\in H_i$ some $r\in R_i$ has $b_i^r=b_i^g$.
- **T4.** Every element of $H_{|C|}$ is $1$.

The suffix is indexed by the subgroup defined above. There is no assumed
coset decomposition, sift result or order. The representative of the base
point may be any element of the stabiliser. A singleton orbit contributes
one factor of $1$. An element of $H$ acting trivially on every base point
must survive to the end, so T4 excludes any nonidentity element of this kind.

**Prove**

- **C1.** For every $g\in G$, `sift` returns true iff $g\in H$.
- **C2.** `order` returns $\prod_i |b_i^{H_i}|=|H|$. Here
  [`HasOrder`](../../lean/Canon/Chain.lean#L185) means that there exists
  a duplicate-free list of the stated length whose members are exactly
  the elements of the specified predicate. This definition also applies
  to a point orbit.

## Reduction and membership

**⟨1⟩1. Prove each $H_i$ is a subgroup**
([`IsSubgroup.stabiliser`](../../lean/Canon/Chain.lean#L29)).
Induct from $H_0$. Write $B=H_i$, $b=b_i$, $R=R_i$ and $D=B_b$.
Identity fixes $b$. If $h,k$ fix $b$ then $b^{hk}=(b^h)^k=b$ and
$b^{h^{-1}}=(b^h)^{h^{-1}}=b$. Closure in $B$ gives closure in $D$.
In particular $1\in H_{|C|}$, so T4 gives equality with $\{1\}$.

**⟨1⟩2. Split one level**
([`Transversal.split_iff`](../../lean/Canon/Chain.lean#L96)).
Prove $g\in B$ iff $g=hr$ for some $r\in R$ and $h\in D$.

> **⟨2⟩1. Restore.** For any $g,r$, $(gr^{-1})r=g$ by the group laws.
> Thus $r,gr^{-1}\in B$ imply $g\in B$
> ([`restore` and `IsSubgroup.restore_mem`](../../lean/Canon/Chain.lean#L80)).
>
> **⟨2⟩2. Strip.** Suppose $r\in B$ and $b^r=b^g$. By
> [`relative_transport`](composition.md#consequences-for-transports),
> $b^{gr^{-1}}=b$. Closure and ⟨2⟩1 give
> $g\in B\iff gr^{-1}\in D$
> ([`IsSubgroup.strip_iff`](../../lean/Canon/Chain.lean#L89)).
>
> **⟨2⟩3. QED.** For $g\in B$ take a match by T3. T1 and ⟨2⟩2 give
> $h=gr^{-1}\in D$, and ⟨2⟩1 gives $g=hr$. Conversely, $D\subseteq B$,
> T1 and closure put every such $hr$ in $B$.

**⟨1⟩3. Execute [`sift`](../../lean/Canon/Chain.lean#L119).**
At $(b,R)$ compute $b^g$ for the current residue $g$. Search $R$ in list
order for the first $r$ with $b^r=b^g$. Reject a miss. On a hit recurse
on the suffix with $gr^{-1}$. On an empty chain test $g=1$ in $G$.
`List.find?` scans a finite list and each recursive call removes a level.
Thus every run terminates, even when some steps leave $g$ unchanged.

**⟨1⟩4. Prove soundness under a weaker hypothesis**
([`sift_sound`](../../lean/Canon/Chain.lean#L129)).
Assume just that every representative in the list belongs to a fixed
subgroup $H$. Induct on the list.

> **⟨2⟩1.** Success on an empty list gives $g=1\in H$.
>
> **⟨2⟩2.** A miss cannot succeed. A hit returns a listed representative
> (`List.mem_of_find?_eq_some`), hence $r\in H$. Induction on the
> successful suffix gives $gr^{-1}\in H$. Apply ⟨1⟩2.⟨2⟩1 in $H$.
>
> **⟨2⟩3. QED.** For a valid chain the weaker hypothesis follows from T1
> and $H_{i+1}\subseteq H_i$ by induction
> ([`Valid.members`](../../lean/Canon/Chain.lean#L105)).

**⟨1⟩5. Prove completeness**
([`Valid.sift_complete`](../../lean/Canon/Chain.lean#L143)).
Induct on `Valid` with invariant $g\in H_i$ at level $i$.

> **⟨2⟩1.** On the empty suffix T4 gives $g=1$, so the test succeeds.
>
> **⟨2⟩2.** T3 rules out a miss by `List.find?_eq_none`. The entry
> returned belongs to $R$ and matches the image by `List.mem_of_find?_eq_some`
> and `List.find?_some`. T1 and ⟨1⟩2.⟨2⟩2 put $gr^{-1}$ in $D$.
>
> **⟨2⟩3. QED.** Apply induction to this residue in the subgroup from ⟨1⟩1.

**⟨1⟩6. QED for C1.** Combine ⟨1⟩4–5
([`Valid.sift_iff`](../../lean/Canon/Chain.lean#L159)). Since the result
is Boolean, rejection is equivalent to $g\notin H$
([`Valid.reject_iff`](../../lean/Canon/Chain.lean#L163)). This includes
a missing image and a nonidentity residue after the last match.

## Counting without enumerating the group at run time

**⟨1⟩7. Show that `HasOrder` gives a unique number**
([`HasOrder.unique`](../../lean/Canon/Chain.lean#L207)).

> **⟨2⟩1. Prove a length bound** ([`length_bound`](../../lean/Canon/Chain.lean#L190)).
> Let $U$ be duplicate-free and let every member of $U$ occur in $V$.
> Induct on $U$. The empty list has length zero. Otherwise split $V$
> at an occurrence of the head of $U$ using `List.mem_iff_append`.
> Removing that occurrence preserves coverage of the tail because the
> head is absent from the tail. Apply induction and add one on each side.
> Thus $|U|\le |V|$, without choosing an equality test.
>
> **⟨2⟩2. QED.** Two witnesses for the same predicate cover each other.
> Apply ⟨2⟩1 in both directions and use antisymmetry of natural order.

**⟨1⟩8. Count a point orbit**
([`Transversal.orbit_order`](../../lean/Canon/Chain.lean#L221)).
The list $[b^r\mid r\in R]$ lies in $b^B$ by T1 and covers it by T3.
It is duplicate-free by T2 and has length $|R|$ by `List.length_map`.
Thus $|b^B|=|R|$.

**⟨1⟩9. Lift a listing of $D$ to a listing of $B$**
([`Transversal.order_mul`](../../lean/Canon/Chain.lean#L233)).
Given a duplicate-free exact listing $U$ of $D$ of length $n$, form
one block $[hr\mid h\in U]$ for each entry $r$ of $R$ and concatenate
the blocks in list order.

> **⟨2⟩1. Coverage and soundness.** By `List.mem_flatMap` and
> `List.mem_map`, an entry is precisely a product $hr$ with
> $h\in D$, $r\in R$. Apply ⟨1⟩2.
>
> **⟨2⟩2. Within a block.** If $hr=kr$, right multiplication by
> $r^{-1}$ gives $h=k$. Since $U$ is duplicate-free the block is too
> (`List.pairwise_map`).
>
> **⟨2⟩3. Between blocks.** For different positions of $R$ with
> entries $r,s$, T2 gives $b^r\ne b^s$. For $h,k\in D$ we have
> $b^{hr}=b^r$ and $b^{ks}=b^s$, so $hr\ne ks$. This and ⟨2⟩2 give
> a duplicate-free concatenation by `List.pairwise_flatMap`.
>
> **⟨2⟩4. QED.** Each block has length $n$. Summing these $|R|$
> equal lengths gives $|R|n$ by `List.length_flatMap`,
> `List.length_map` and `List.sum_replicate_nat`. Together with
> ⟨2⟩1–3 this witnesses `HasOrder` for $B$.

**⟨1⟩10. Prove C2**
([`Valid.order_exact`](../../lean/Canon/Chain.lean#L265)).
[`order`](../../lean/Canon/Chain.lean#L262) maps the finite list to
representative counts and takes their natural number product.

> **⟨2⟩1. Empty suffix.** By ⟨1⟩1 and T4 the list $[1]$ is exact and
> duplicate-free ([`IsSubgroup.order_one`](../../lean/Canon/Chain.lean#L214)).
> Its length is the empty product $1$.
>
> **⟨2⟩2. Step.** By induction the listing of $D$ has length equal to
> the suffix product. Use ⟨1⟩9 to multiply that length by $|R|$,
> the point orbit size by ⟨1⟩8.
>
> **⟨2⟩3. QED.** Induction yields an exact listing of $H$, unique
> in length by ⟨1⟩7. Only the existence proof constructs the blocks.
> The executable definition just traverses the lists and multiplies.

**⟨1⟩11. Handle the boundary cases.** The listing in ⟨1⟩10 contains
$1$ by ⟨1⟩1, so its length is positive
([`Valid.order_pos`](../../lean/Canon/Chain.lean#L270)).
If the product is one, the listing is a singleton containing $1$, so
every member equals $1$. Conversely, for a trivial group $[1]$ is exact.
Apply ⟨1⟩7 to it and the listing in ⟨1⟩10
([`Valid.order_eq_one_iff`](../../lean/Canon/Chain.lean#L275)).
In particular the empty chain decides the identity subgroup by ⟨1⟩3.

**⟨1⟩12. QED** ([`chain_exact`](../../lean/Canon/Chain.lean#L288)).
Pair ⟨1⟩6 and ⟨1⟩10. The count is for elements of $H$, even when
different elements have the same image at some levels.

## What a certificate checker can reuse

**⟨1⟩13. Construct a level from an orbit table**
([`Transversal.of_orbit`](../../lean/Canon/Chain.lean#L64)).
Assume a duplicate-free list $Y$ covering $b^B$ and a function $t$
with $t(y)\in B$ and $b^{t(y)}=y$ for each $y\in Y$.

> **⟨2⟩1.** Set $R=[t(y)\mid y\in Y]$. The first entry condition
> gives T1. Mapping the base action over $R$ recovers $Y$ by the second
> condition and `List.map_congr_left`, giving T2.
>
> **⟨2⟩2. QED.** For $g\in B$, coverage gives $b^g\in Y$.
> Then $t(b^g)\in R$ matches $g$, proving T3.

**⟨1⟩14. Prepend a level to a verified suffix**
([`Valid.cons_of_sifts`](../../lean/Canon/Chain.lean#L170)).
Assume T1–T3 for $(b,R)$ in $B$. Suppose a suffix is independently
valid for a subgroup $J\subseteq D$. Let $F$ be a finite list with the
following spanning property. Every subgroup of $G$ containing $F$
contains $D$. Suppose every entry of $F$ sifts successfully through
that suffix.

> **⟨2⟩1.** `List.all_eq_true` gives the success of each individual
> sift. By ⟨1⟩4 in $J$, every entry of $F$ belongs to $J$.
>
> **⟨2⟩2.** Apply the spanning property with $J$ to get $D\subseteq J$.
> The independent inclusion gives equality. Sifting here uses the
> already verified suffix alone.
>
> **⟨2⟩3. QED.** Rewrite the suffix predicate by ⟨2⟩2 and apply
> `Valid.cons`. This proves validity for $B$.

For a checker using [`Canon.Schreier`](../../lean/Canon/Schreier.lean),
`checked_orbit` and `treeTransversal` provide the coverage and transport
facts for ⟨1⟩13. The tree supplies distinctness. To discharge the spanning
condition in ⟨1⟩14, use `generators_exact` and induct on `Closure` in
the subgroup containing those generators.

**Remaining obligations.** These theorems do not validate raw data.
A checker must tie every level to the input action and generators. It
must verify the claimed transports, point orbit coverage and distinctness,
justify the next subgroup's inclusion and the spanning property, and
establish T4. A generator-based description of $J$ must still
prove that its generators lie in $B$ and fix $b$. At the root, generator
words and membership checks must establish both inclusions with the
requested group. Equality must preserve the full group element, including
any sign. The results concern the typed Lean functions and imply no
correspondence with Rust, external encodings or resource limits.

## A noncommutative test and two mutations

**⟨1⟩15. Check the [two-row example](../../lean/Canon/Chain.lean#L294).**
A point is a pair of bits $(j,x)$. An element $g=(i,a_0,a_1)$ acts by
$(j,x)^g=(j\oplus i,x\oplus a_j)$. Use all eight triples.

> **⟨2⟩1. Laws.** For $h=(k,c_0,c_1)$ the product $gh$ has row bit
> $i\oplus k$ and flip bits $a_j\oplus c_{j\oplus i}$.
> This is the result of acting twice. For a third element with flips
> $d$, either bracketing adds $d_{j\oplus i\oplus k}$ to that flip.
> Associativity follows from XOR associativity. The zero triple is the
> identity and the inverse keeps $i$ and uses flips $a_{j\oplus i}$,
> cancelling in either order ([`group` and `points`](../../lean/Canon/Chain.lean#L302)).
>
> **⟨2⟩2. Validity** ([`Example.valid`](../../lean/Canon/Chain.lean#L328)).
> At $(0,0)$ take the four representatives $(i,a,0)$, giving the
> four different images $(i,a)$. Fixing this point forces $i=a_0=0$.
> At $(1,0)$ take both remaining elements $(0,0,a_1)$. Their images
> are $(1,a_1)$ and fixing this point forces $a_1=0$. This gives T1–T4.
>
> **⟨2⟩3. Decisions** ([`Example.decisions`](../../lean/Canon/Chain.lean#L342)).
> The kernel evaluates all eight inputs on the full chain, the one-level
> suffix and the empty chain. Their membership tests agree respectively
> with all triples, $i=a_0=0$, and just the zero triple. The full product
> is $4\cdot2=8$. In particular $(1,0,1)$ matches $(1,0,0)$ first.
> Stripping on the right leaves $(0,0,1)$ in the stabiliser. Stripping
> on the left would leave $(0,1,0)$ outside it.
>
> **⟨2⟩4. Truncation** ([`Example.truncated`](../../lean/Canon/Chain.lean#L351)).
> Drop the second level. The element $(0,0,1)$ matches identity at
> the first level and remains nonidentity. The final test rejects it.
> This contradicts ⟨1⟩5 for the full group, proving the truncation invalid.
>
> **⟨2⟩5. Duplicate image** ([`Example.duplicate_image`](../../lean/Canon/Chain.lean#L362)).
> Prepend $(0,0,1)$ to the first list. It shares the identity's image
> of $(0,0)$, violating T2. Kernel evaluation still accepts all eight
> elements, yet the product becomes $5\cdot2=10$. Thus membership
> agreement alone cannot certify the order. **QED.**
