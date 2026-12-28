# Stabiliser orders and the seven surviving wiring classes

**Module** [Canon.Paired](../../lean/Canon/Paired.lean). This proof joins
[wirings](wiring.md) (W1–W3), [alternating cycles](alternating.md)
(A1–A4), [cycle symmetries](cycle-symmetry.md) (C1–C5) and
[partitions](partitions.md) (P1–P3).

## Statement

**Assume** $n\ge 0$. Each of two distinguished boundaries has ports
$U_n=\{0,\ldots,n-1\}\times\{0,1\}$. The partner map $J$ reverses the
second coordinate. A raw wiring $w$ is a bijection from left ports to
right ports. Name a wire by its left endpoint. Its partners at the left
and right vertices are given by
$$
L=J,\qquad R_w=w^{-1}\circ J\circ w.
$$
Write $M_w=(L,R_w)$. A wiring is connected if some wire reaches all
wires by finite sequences of moves along either matching. The empty
wiring is disconnected.

Let $H_n$ consist of the permutations of $U_n$ commuting with $J$.
A move $(a,b)\in H_n\times H_n$ sends $w$ to $b\circ w\circ a^{-1}$.
Its sign bit $\epsilon(a)$ is the parity of the number of $i$ for which
$a(i,0)$ has second coordinate $1$. A bit of one means negative.
Permutations of whole pairs without reversals and all moves confined to
the right have sign bit zero. Write $S_w$ for the **full** stabiliser,
the set of $(a,b)$ with $b\circ w=w\circ a$. These are the definitions
in [Canon.Wiring](../../lean/Canon/Wiring.lean).

Let $p$ be `signature w`, the nonincreasing list of component half-lengths
of $M_w$. Let $m_k$ count occurrences of $k$ in $p$. Half-length $k$
means $2k$ wires, with $k$ vertices on each side.

**Prove**

- **B1.** There is a bijection from the wires of $w$ to the family of
  $m_k$ standard cycles of each half-length $k$, preserving both colours.
- **B2.** For every $w$, the stabiliser order and the sign test satisfy
  $$
  |S_w|=\prod_{k=1}^n (2k)^{m_k}m_k!,
  \qquad
  (\forall (a,b)\in S_w,\ \epsilon(a)=0)
  \iff
  (\forall k\in p,\ k\bmod 2=0).
  $$
- **B3.** A class survives if no representative has a negative fixer.
  Among the 42 classes for $n=10$, exactly seven survive. There is one
  connected class and it survives.

A size claim `Size X s` asserts the existence of a bijection from $X$ to
`Fin s`. Classes are elements of `Wiring.Classes n`, the quotient of all
raw wirings under the given action.

## Construct the change of coordinates

**⟨1⟩1. Bound the sizes** ([`signature_bounds`](../../lean/Canon/Paired.lean#L74)).
By W3 (`signature_partition`), $p$ is a partition of $n$. Thus each
part is positive and at most $n$ by `IsPartition.le_total`. Every
occurrence is therefore counted by the vector $\mu(i)=m_{i+1}$ for
$i\in\mathrm{Fin}(n)$.

**⟨1⟩2. Decompose the cycle family.** For any vector $\mu$ of length
$d$, the [family](../../lean/Canon/CycleSymmetry.lean) has wires
$(i,j,t,b)$ with $k=i+1$, $0\le i<d$, $0\le j<\mu(i)$,
$0\le t<k$ and $b\in\{0,1\}$. The component label is $c=(i,j)$.
Within it the left matching exchanges $(t,0)$ and $(t,1)$, and the
right exchanges $(t,1)$ and $((t+1)\bmod k,0)$. Both are fixed-point-free
involutions by `family_matchings`, giving
[`family`](../../lean/Canon/Paired.lean#L27).

> **⟨2⟩1. First return** ([`returns_iff`](../../lean/Canon/Paired.lean#L35),
> [`copyCycle`](../../lean/Canon/Paired.lean#L43)). Both modules define
> a walk of zero steps as the identity. Each step follows the left
> then the right mate. Induction on the step count identifies the two
> walks. Hence `family_period` says that a walk of $s$ steps
> returns to its start iff $k$ divides $s$. Start at $(0,0)$ within
> $c$. The walk returns at $k$, and every positive multiple of $k$ is
> at least $k$. This supplies an `Alternating.Cycle` with half-length
> $k$, including the double edge at $k=1$.
>
> **⟨2⟩2. Exact membership** ([`mem_copyCycle`](../../lean/Canon/Paired.lean#L50)).
> By A1 (`Cycle.reachable_iff`), a wire lies in this cycle iff it is
> reachable from its start. Reachability in both modules means membership
> in every set containing the start and closed under both partners.
> By C5 (`family_reachable_iff`) this holds iff its label is $c$.
>
> **⟨2⟩3. Cover without repetition**
> ([`family_decomposition`](../../lean/Canon/Paired.lean#L55)).
> List the labels once each by `components_mem` and `components_nodup`.
> Each cycle lists distinct wires by A1. By ⟨2⟩2 distinct labels cannot
> share a wire, and every wire occurs in the cycle indexed by its own
> label. Thus concatenation lists all wires exactly once.
>
> **⟨2⟩4. Recover the parts** ([`family_parts`](../../lean/Canon/Paired.lean#L67)).
> Specialise to the vector in ⟨1⟩1. Mapping each label to the
> half-length of its cycle gives $i+1$ by ⟨2⟩1. By C5
> (`components_perm`) and the bounds of ⟨1⟩1 this list permutes $p$.
> Equal lengths occur once per copy.

**⟨1⟩3. QED for B1** ([`family_iso`](../../lean/Canon/Paired.lean#L80)).
Apply [`decompose_spec`](../../lean/Canon/Alternating.lean) to $M_w$
using `ports_cover`. By W3 (`signature_perm`) its list of half-lengths
permutes $p$, hence permutes the list of ⟨1⟩2 by transitivity and
symmetry. By A3 (`iso_of_parts_perm`) there is a bijective map $e$
satisfying $eL=L'e$ and $eR_w=R'e$, where $L',R'$ are the two family
matchings. Choose a preimage of each target wire by surjectivity.
Injectivity makes this a two-sided inverse. The argument also covers
the empty decomposition since it never selects a label from an empty list.

## Transport stabilisers and signs

**⟨1⟩4. Count every fixing pair**
([`stabiliser_order`](../../lean/Canon/Paired.lean#L96)).

> **⟨2⟩1. Project to the wires.** By W1 (`stabiliserBij`), projection
> $(a,b)\mapsto a$ is a bijection from $S_w$ to the automorphisms of
> $M_w$. The inverse pairs $a$ with $w\circ a\circ w^{-1}$. In particular
> each automorphism of $M_w$ determines exactly one right permutation.
>
> **⟨2⟩2. Conjugate.** For $e$ from ⟨1⟩3, send $a$ to
> $e\circ a\circ e^{-1}$. The two equations there imply commutation
> with both family matchings. Conjugation by $e^{-1}$ is the inverse
> by C4 (`autoBij`). Thus the family count applies to $S_w$ by
> composition of bijections (`Size.via`).
>
> **⟨2⟩3. Multiply the choices.** By C2, automorphisms preserve
> half-length, permute the $m_k$ copies and choose an independent motion
> on each source copy. All such choices work and the images determine
> them uniquely (`familyBij`, `copiesBij`). C1 gives $2k$ motions per
> cycle (`cycleBij`). Hence the factor is $(2k)^{m_k}m_k!$. It is one
> for $m_k=0$. By P3 (`stabilizerOrder_ofFn`) this product over the
> full range equals `Partitions.stabilizerOrder p`. The factorial used
> there satisfies $0!=1$ and $(s+1)!=(s+1)s!$, so `parts_order_eq`
> identifies the count with that exact expression.

**⟨1⟩5. Detect a negative fixer**
([`survives_iff`](../../lean/Canon/Paired.lean#L104)).

> **⟨2⟩1. Preserve the sign.** Projection in ⟨1⟩4 retains $a$, hence
> the sign by W1 (`odd_stabiliser_iff`). The coordinate map $e$ need
> not preserve the choice of first slot of each left pair. By C4 the
> XOR of slot reversals equals the parity of the permutation of wires.
> This parity is unchanged by conjugation (`LeftPairs.negative_transport`).
> Thus a negative fixer exists in $S_w$ iff one exists in the family
> (`transported_odd_iff`, `family_odd_iff`).
>
> **⟨2⟩2. Characterise the obstruction.** By C1 and C3, pure exchanges
> of copies and rotations are positive. Each reflection exchanges $k$
> disjoint pairs of wires, so contributes $k\bmod 2$ to the sign bit.
> If every present $k$ is even, all motions in ⟨1⟩4 give zero bit.
> Conversely, for an odd $k$ with $m_k>0$, reflect one such copy and
> act identically elsewhere. This gives a negative family automorphism.
> The inverse maps of ⟨1⟩4 give a negative pair fixing $w$.
>
> **⟨2⟩3. Negate the existence statement.** A Boolean differs from
> true iff it equals false. Thus absence of a negative fixer is equivalent
> to every family automorphism having bit zero. By ⟨1⟩1 and
> `parts_survive_iff` this is exactly `Partitions.survives p = true`.

**⟨1⟩6. QED for B2.** Combine ⟨1⟩4–5.
[`paired_blocks_exact`](../../lean/Canon/Paired.lean#L115) joins these
conclusions with W3 for the same $w$. Equality of signatures is equivalent
to being in the same class, and connectivity is equivalent to having
one part.

## Count the quotient

**⟨1⟩7. Interpret each test on classes**
([`class_test`](../../lean/Canon/Paired.lean#L136)).
Suppose a property $P(w)$ is equivalent to a Boolean test on the
signature. If $P$ holds for every representative of $q$, take any one
by `Quot.exists_rep`. Its signature is `classSignature q`, so the test
holds there. Conversely, if the test holds there, every representative
has that signature by W3 and hence has $P$.

> **⟨2⟩1.** Apply this observation to ⟨1⟩5. The predicate
> [`Survives`](../../lean/Canon/Paired.lean#L128) quantifies over all
> representatives of a class. It is equivalent to the all-even test
> ([`class_survives_iff`](../../lean/Canon/Paired.lean#L146)).
>
> **⟨2⟩2.** Apply it to connectivity in ⟨1⟩6. The predicate
> [`Connected`](../../lean/Canon/Paired.lean#L133) is equivalent to the
> one-part test ([`class_connected_iff`](../../lean/Canon/Paired.lean#L150)).
> By W3 every class signature is a partition, so P2 (`mem_connected`)
> forces $n>0$ and signature $[n]$ in this case. By ⟨2⟩1 a connected
> class survives iff $n$ is even
> ([`connected_survives_iff`](../../lean/Canon/Paired.lean#L155)).

**⟨1⟩8. Restrict the count.** W3 (`filtered_size`) numbers the classes
passing a signature test by the positions in the corresponding filtered
partition list. Every passing partition occurs exactly once by P1 and W3.

> **⟨2⟩1.** Substitute ⟨1⟩7 step ⟨2⟩1 to count the surviving classes
> ([`survivors_size`](../../lean/Canon/Paired.lean#L163)). At $n=2m$,
> halving every part gives a partition of $m$, with doubling as inverse
> by P2 (`count_surviving`). Hence the number of survivors is the
> number of partitions of $m$
> ([`survivors_even`](../../lean/Canon/Paired.lean#L175)).
>
> **⟨2⟩2.** For connected survivors take the conjunction of the two
> tests in ⟨1⟩7. By `List.filter_filter` the resulting list is the
> surviving list filtered again for connectivity
> ([`connected_survivors_size`](../../lean/Canon/Paired.lean#L168)).

**⟨1⟩9. QED for B3.** By W3 there are 42 classes at $n=10$.
By ⟨1⟩8 step ⟨2⟩1 with $m=5$ and `Partitions.count_partitions_five`
there are [seven survivors](../../lean/Canon/Paired.lean#L179).
[`Partitions.survivors_ten`](../../lean/Canon/Partitions.lean) lists
their signatures as
$$
[10],\ [8,2],\ [6,4],\ [6,2,2],\ [4,4,2],\ [4,2,2,2],\ [2,2,2,2,2].
$$
By ⟨1⟩7 step ⟨2⟩2 and W3 there is
[one connected class](../../lean/Canon/Paired.lean#L182), with signature
$[10]$. It survives by evenness. Equivalently, ⟨1⟩8 step ⟨2⟩2 and
`Partitions.count_connected_surviving_ten` give
[one connected survivor](../../lean/Canon/Paired.lean#L185).

## Checks and scope

The [small wiring checks](../../lean/Canon/Paired.lean#L195) apply B2 to
three raw inputs. The empty signature gives order one and no negative
fixer. On four ports the identity gives $[1,1]$ by `identity_signature`,
with order $2^2\cdot 2!=8$. Flipping the first pair on both sides is a
negative fixer (`identity_odd`). Swapping the middle two right images
gives the array $[0,2,1,3]$ with signature $[2]$ by `square_signature`.
Its stabiliser has order four and all four moves are positive.

The input includes the inverse laws of the wiring. The signature and
partition tests terminate by A2, A4 and P1–P3. The change of coordinates
and size witnesses are existence proofs using choice. There is no search
budget or certificate input. The counts concern equivalence classes
before any sum over labelled contributions. The proof does not verify
Rust code, integer overflow handling or a choice of canonical labelling.

Run from the repository root with the pinned toolchain.

```sh
cd lean
lake build Canon.Paired
lake env leanchecker --fresh Canon.Paired
```
