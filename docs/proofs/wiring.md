# From labelled wirings to 42 classes

**Module** [Canon.Wiring](../../lean/Canon/Wiring.lean). Local theorem names
below are in `Canon.Wiring`. The argument uses
[alternating cycles](alternating.md), the bijections and inversion parity in
[cycle symmetries](cycle-symmetry.md) and the
[partition enumeration](partitions.md).

## Statement and scope

**Assume** $n\ge 0$. The left and right boundaries are distinguished copies
of $U_n=\{0,\ldots,n-1\}\times\{0,1\}$ (`Port n`). Write $L$ on the left
and $R$ on the right for the same operation $(i,t)\mapsto(i,1-t)$.
A labelled wiring $w$ is any bijection from left ports to right ports
(`Raw n`). Its value at $x$ names the right endpoint of the wire starting
at $x$. Two wires may join the same pair of vertices. They remain distinct.

A boundary permutation preserves pairs iff it commutes with the partner
map. Write $H_n$ for these permutations (`Boundary n`). The two copies act
independently. We compose functions right to left with $\circ$ and write
products of moves in order of application. With $a,b\in H_n$ we set
$$
w^{(a,b)}=b\circ w\circ a^{-1}.
$$
The sign bit of this move is the parity of the number of source pairs
$i$ for which $a(i,0)$ has second coordinate $1$. A true bit means negative.
The right action contributes no sign.

**Prove**

- **W1.** For any $w,v$, projection $(a,b)\mapsto a$ gives a bijection
  between transports from $w$ to $v$ and colour-preserving isomorphisms
  from $M_w=(L,w^{-1}\circ R\circ w)$ to $M_v$. It preserves signs.
  At $v=w$ this identifies the full stabiliser with the automorphism group.
  See [`isIso_iff`](../../lean/Canon/Wiring.lean#L111),
  [`signed_iff`](../../lean/Canon/Wiring.lean#L130) and
  [`stabiliserBij`](../../lean/Canon/Wiring.lean#L146).
- **W2.** Two wirings are equivalent iff their component half-length lists
  agree up to permutation, including multiplicity. Every pair of matchings
  on $2n$ wires is isomorphic to some $M_w$ on the fixed boundaries.
  See [`equivalent_iff_parts`](../../lean/Canon/Wiring.lean#L163) and
  [`realise`](../../lean/Canon/Wiring.lean#L221).
- **W3.** Nonincreasing lists of half-lengths put the quotient in bijection
  with partitions of $n$. Exactly the one-part classes are connected.
  At $n=10$ the $20!$ labelled wirings have **42 unsigned classes**, exactly
  **one connected**. See [`signature_range`](../../lean/Canon/Wiring.lean#L245),
  [`twenty_ports`](../../lean/Canon/Wiring.lean#L477) and
  [`connected_ten`](../../lean/Canon/Wiring.lean#L339).

The character is evaluated on individual moves.
[Canon.Paired](../../lean/Canon/Paired.lean) uses the automorphisms of
cycles and their exchanges to determine which classes survive and to
compute each stabiliser order. The [gate 6 plan](../plan.md#6-classify-twenty-port-wirings)
separates these questions from the unsigned count.

## Proof of W1

**⟨1⟩1. Determine the boundary permutations.** Fix one boundary.
A permutation taking each pair onto a pair must send the mate of $x$
to the mate of its image, since the images are distinct.
Conversely this equation sends an entire block to a block.
`Boundary` uses `CycleSymmetry.Auto` with both partner maps equal, so
the two preservation fields impose the same equation.

> **⟨2⟩1. Extract the coordinates** (`flips`, `boundary_apply`,
> `pair_index`, `pairPerm`). Write $a(i,0)=(p(i),s(i))$. Commutation
> gives $a(i,1)=(p(i),1-s(i))$, hence
> $a(i,t)=(p(i),s(i)\oplus t)$. The pair index of the image
> is independent of $t$. Apply this also to $a^{-1}$ and project both
> inverse laws to the first coordinate. The induced pair maps are inverse.
>
> **⟨2⟩2. Reconstruct the permutation** (`relabel`, `boundaryBij`).
> Given any permutation $p$ and any $n$ bits $s$, the formula of ⟨2⟩1
> commutes with the partner map. Its inverse sends $(j,t)$ to
> $(p^{-1}(j),s(p^{-1}(j))\oplus t)$. Evaluation at $(i,0)$
> recovers $p,s$. This proves both inverse laws for the parametrisation.

**⟨1⟩2. Determine the sign.** For $a$ as in ⟨1⟩1 put
$\epsilon(a)=\bigoplus_i s(i)$ (`negative`, `negative_relabel`).

> **⟨2⟩1. Character law** (`negative_mul`, `negative_symm`).
> Applying $a$ and then $c$ gives bits
> $s_a(i)\oplus s_c(p_a(i))$ by ⟨1⟩1. XOR distributes over
> these pointwise sums and is unchanged by permuting indices
> (`CycleSymmetry.xorFin_xor`, `xorFin_perm`). Thus the sign bits add
> modulo two. The identity has all bits zero. Apply the law to $a,a^{-1}$
> to see that the forward map and position pullback have the same sign.
>
> **⟨2⟩2. Elementary moves** (`whole_pairs_positive`,
> `single_flip_negative`). Any permutation of whole pairs with no
> reversals has zero sign bit. A single reversal gives one by
> `CycleSymmetry.xorFin_single`.
>
> **⟨2⟩3. Edge parity** (`boundary_parity`). Name wires by their left
> endpoints. For any injective rank and any listing of these endpoints
> exactly once, compare the inversion parities before and after applying
> $a$. By `CycleSymmetry.edgeParity_perm` we can list each $(i,0)$
> immediately before $(i,1)$. By [C4](cycle-symmetry.md#edge-parity-and-change-of-labels)
> (`LeftPairs.parity`), permuting entire
> blocks contributes an even number of crossings and a reversed block
> contributes one. `port_negative` identifies the result with
> $\epsilon(a)$. This proves the assertion independently of the listing.

**⟨1⟩3. Read the incidence and action equations** (`matchings`,
`act_eq_iff`, `act_one`, `act_mul`). The other wire at the same left
vertex is $Lx$. The other wire at the same right vertex starts at
$T_w x=w^{-1}(R(w(x)))$. Both partner maps are fixed-point-free
involutions by `flip_flip`, `flip_ne` and cancellation of $w,w^{-1}$.
These are precisely the two named matchings of $M_w$. Substitution of
$a(x)$ into the action, or of $a^{-1}(x)$ into the equation below, gives
$$
w^{(a,b)}=v\quad\Longleftrightarrow\quad
v\circ a=b\circ w.
$$
The identity pair fixes $w$. Applying $(a,b)$ then $(c,d)$ gives
$(d\circ b)\circ w\circ(c\circ a)^{-1}$, the stipulated product action.

**⟨1⟩4. Project a transport** (`iso_of_act`, `right_unique`).
Assume the square in ⟨1⟩3. The left colour is preserved because $a\in H_n$.
For the right colour compute
$$
v\circ a\circ T_w
=b\circ R\circ w
=R\circ b\circ w
=R\circ v\circ a
=v\circ T_v\circ a.
$$
Cancel $v$. Thus $a$ is an isomorphism. The square also forces
$b=v\circ a\circ w^{-1}$, so no additional right permutation can lie
over the same left permutation.

**⟨1⟩5. Lift an isomorphism** (`liftRight`, `liftRight_commutes`,
`act_of_iso`, `isIso_iff`). Assume a bijection $a$ intertwines both
colours. It belongs to $H_n$ by the left equation. Define $b$ by the
forced formula in ⟨1⟩4. For every $y$, put $x=w^{-1}y$. Then
$$
b(Ry)=v(a(T_w x))=v(T_v(a x))=R(b y).
$$
Thus $b\in H_n$. Its definition gives the square of ⟨1⟩3. For an
isomorphism given by injectivity and surjectivity, `pack` chooses a
preimage at each target. Surjectivity gives the right inverse law and
injectivity gives the left one.

**⟨1⟩6. QED for W1.** By ⟨1⟩4–5 projection and lifting are inverse.
Existence in either direction gives `equivalent_iff`. The same left map
is retained, so ⟨1⟩2 gives `signed_iff` for each prescribed sign. At
$v=w$, `stabiliserBij` packages both maps with their inverse proofs.
The left projection preserves the sign by definition (`stabiliser_sign`).
Transporting a witness in either direction and using ⟨1⟩2 step ⟨2⟩3
gives `odd_stabiliser_iff`.

## Proof of W2

**⟨1⟩7. Classify the reductions** (`equivalent_iff_parts`).
For arbitrary decompositions $C,D$ of $M_w,M_v$, W1 gives equivalence
iff the systems are isomorphic. Apply [A3](alternating.md)
(`Alternating.isomorphic_iff`). The criterion is permutation of the
two lists of half-lengths. By [A1](alternating.md) the two colours count
the two kinds of vertices of each component, including the double edge
when $k=1$.

**⟨1⟩8. Label an arbitrary pair system** (`label_pairs`). Assume a set
$X$ given by a list of $2n$ elements without repetitions covering $X$.
Let $F$ be any fixed-point-free involution on it. We seek a bijection
$u$ to $U_n$ satisfying $u\circ F=L\circ u$.

> **⟨2⟩1. Enumerate the target** (`ports`, `ports_length`, `ports_cover`,
> `ports_nodup`). List all pairs $(i,0)$ and then all $(i,1)$, each row
> in increasing order of $i$. The first projection is injective within
> each row and the second distinguishes rows. This covers $U_n$ once,
> with length $2n$.
>
> **⟨2⟩2. Duplicate the one colour** (`repeated_parts`).
> In $(F,F)$ a two-step walk returns immediately because $F^2=1$.
> Thus every first positive return equals one. By
> [A2](alternating.md) (`decompose_spec`, `Decomposition.size`),
> the sum of half-lengths is $n$. Therefore every decomposition has
> exactly $n$ copies of $1$. The same argument applies to $(L,L)$
> using ⟨2⟩1.
>
> **⟨2⟩3. Match the lists.** Their equality in ⟨2⟩2 gives an isomorphism
> by `Alternating.iso_of_parts_perm`. Its first preservation equation
> is the required label equation. The inverse is supplied as in ⟨1⟩5.

**⟨1⟩9. QED for W2** (`realise`). Let $P=(F,G)$ be any two matchings
on the $X$ of ⟨1⟩8. Use ⟨1⟩8 independently for $F,G$ to obtain
bijections $u,t$ with $u\circ F=L\circ u$ and $t\circ G=R\circ t$.
Wire $u(x)$ to $t(x)$, i.e. set $w=t\circ u^{-1}$. Then
$$
T_w\circ u=u\circ t^{-1}\circ R\circ t=u\circ G.
$$
Hence $u$ identifies $P$ with $M_w$. Together with ⟨1⟩7 this proves
the classification on the *fixed* boundaries. In particular there is no
extra restriction on the half-lengths from the original pair labels.

## Proof of W3

**⟨1⟩10. Compute a single signature** (`signature`, `signature_perm`,
`signature_eq_iff`, `connected_iff`). Use the list of ⟨1⟩8 step ⟨2⟩1
to compute `Alternating.profile` and reverse it. [A2 and A4](alternating.md)
give termination of the finite decomposition and correctness of sorting.
Reversal terminates by list recursion. `Decomposition.profile_perm` and
`List.reverse_perm` give the same parts as any decomposition. Reversal
is injective, so by `profile_eq_iff` and W1 signature equality is
equivalent to wiring equivalence. By `connected_iff_profile_length` and
preservation of length under reversal, `Partitions.connected` is true
exactly for connected wirings.

**⟨1⟩11. Determine the image** (`signature_range`,
`signature_partition`). Fix any list $p$. By `Alternating.profile_range`
from [A4](alternating.md), the reverse of $p$ occurs as the profile of
some matchings on $U_n$ iff its entries are positive and nondecreasing
and their doubled sum is $2n$. Reversal preserves sum and membership and
reverses the order condition. Thus the conditions are exactly
`Partitions.IsPartition n p`, or equivalently membership in
`partitions n` by [P1](partitions.md). Necessity follows by applying this
to $M_w$. For sufficiency, realise those matchings by ⟨1⟩9, which
preserves the profile, then apply ⟨1⟩10.

**⟨1⟩12. Count the quotient** (`classes_size`, `filtered_size`).
Here `Size A m` means there exists a bijection from $A$ to
$\{0,\ldots,m-1\}$.

> **⟨2⟩1. Pass to classes** (`equivalence`, `Classes`,
> `classSignature`, `classSignature_injective`, `classSignature_range`).
> By ⟨1⟩10 wiring equivalence is equality of an invariant and is
> therefore an equivalence relation. The invariant descends to its
> quotient. If two classes have equal signatures, choose representatives.
> By ⟨1⟩10 these are equivalent, so the classes are equal. By ⟨1⟩11
> the image remains precisely the enumerated partitions.
>
> **⟨2⟩2. Number the classes** (`count_image`). Suppose $f$ is injective
> with image the members of a duplicate-free list $S$. For each index
> $i$ choose a preimage $g(i)$ of $S[i]$. Equal values of $g$ imply
> equal entries of $S$, hence equal indices. For every $x$, some entry
> equals $f(x)$, and injectivity gives $g(i)=x$ at that index. Thus
> $g$ is a bijection. Invert it as in ⟨1⟩5. Apply this to ⟨2⟩1 using
> `Partitions.partitions_nodup`.
>
> **⟨2⟩3. Restrict the count.** For any Boolean predicate on signatures,
> the restricted invariant stays injective. Its image is precisely the
> filtered list by `List.mem_filter` and ⟨2⟩1. Filtering preserves
> distinctness, so ⟨2⟩2 applies again.

**⟨1⟩13. Count before quotienting** (`raw_order`, `boundary_order`,
`acting_order`). By the [counting rules](cycle-symmetry.md#counting-rules)
(`CycleSymmetry.Size.prod`) there are $2n$ ports.
A numbering of the ports conjugates their permutations to those of
$2n$ indices, with the reverse conjugation as inverse (`renamePerm`).
Thus `CycleSymmetry.permutation_order` gives $(2n)!$ raw wirings.
By ⟨1⟩1, `Size.power` and the same permutation theorem, there are
$2^n n!$ choices on each side and $(2^n n!)^2$ choices for both sides.
`Partitions.factorial_unique` identifies the two modules' factorials
from their common recursion (`factorial_eq`).

**⟨1⟩14. QED for W3** (`classes_ten`, `connected_ten`, `twenty_ports`).
Take $n=10$ in ⟨1⟩12–13. [P1 and P2](partitions.md)
(`count_partitions_ten`, `count_connected_ten`) give 42 signatures,
exactly one with a single part, $[10]$. By ⟨1⟩10 these count the
unsigned classes and the connected classes among all $20!$ labelled
wirings. No enumeration of the labelled wirings enters the count.

## Regression checks and verification boundary

- At $n=0$, `zero_pairs` uses ⟨1⟩12–13 and `partitions_zero`.
  There is one wiring, one class, an empty signature and no starting
  wire for connectivity. The action and lifting arguments never choose
  a distinguished port.
- The identity has $n$ double edges by ⟨1⟩8 step ⟨2⟩2
  (`identity_signature`). Given a pair index, swapping its two ports
  on both sides fixes the identity by ⟨1⟩3 and has negative sign by
  ⟨1⟩2 (`identity_odd`).
- In consecutive port order $2i+t$, change the identity array
  $[0,1,2,3]$ to $[0,2,1,3]$ (`Examples.square`). Swapping the two
  middle images is involutive (`swap_twice`). The new tour goes
  $0,1,3,2,0$, using the left colour first. Kernel reduction yields
  $[2]$ (`square_signature`), so ⟨1⟩10 excludes equivalence to the
  original $[1,1]$ (`different_class`).

The Lean input contains a bijection with both inverse laws. `signature`
computes on that input. Choice is used in existence and counting proofs.
There is no certificate parser or search budget here. The proof covers
the mathematical action behind [the paired Rust model](../../src/paired.rs).
It makes no claim about Rust validation, the order of its walk or its
particular representative or transporter.

Run with the repository's pinned Lean toolchain from the repository root.

```sh
cd lean
lake build Canon.Wiring
lake env leanchecker --fresh Canon.Wiring
```
