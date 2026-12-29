# Why five alternating wires vanish in four dimensions

Cut five contracted edges. Hold the indices at the first ends fixed, then
reconnect the second ends in all $120$ ways with the sign of the permutation.
In four dimensions the sum vanishes. No property of the tensor entries
is needed.

[Lean proof](../../lean/Canon/Antisymmetriser.lean) ·
[Sign convention](../../lean/Canon/Wreath.lean) ·
[Orbit census](invariant-mass.md)

## The local statement

**H1.** Put $[n]=\{0,\ldots,n-1\}$. An assignment of values is a map
$a:[n]\to[d]$. A function $f:[d]^{[n]}\to K$ over a field $K$ reads the
permuted values. It includes all tensor entries held fixed in this sum.

**H2.** The list of permutations contains every member of $S_n$ once.
Equivalently, it is duplicate-free, consists of permutations of $[n]$ and
has length $n!$.

**Claim.** When $n>d$,

$$
\sum_{p\in S_n}\operatorname{sgn}(p)\, f(a\circ p)=0.
$$

**⟨1⟩1.** Some distinct $i,j$ have $a(i)=a(j)$. Otherwise the list of $n$
values would have no duplicates and would be a subset of a list of length
$d$. This proves `collision`.

**⟨1⟩2.** Exchanging $i,j$ reverses the inversion sign.

* **⟨2⟩1.** Write $t=(i\,j)$. Enumerate the slots starting with $i,j$,
  followed by all remaining slots. Relative inversion parity is independent
  of the list used to enumerate them by `edgeParity_perm`.
* **⟨2⟩2.** On this list, $t$ exchanges just the first two positions.
  Their comparisons with each later element contribute the same total.
  Their mutual comparison reverses. This gives `swap_odd`.
* **⟨2⟩3.** Parity adds modulo two under composition by `edgeParity_mul`.
  Therefore $p\mapsto t\circ p$ interchanges even and odd permutations.

**⟨1⟩3.** Since $a\circ t=a$, the two evaluations in each pair agree.
The map in ⟨1⟩2 is its own inverse, giving a bijection from the odd terms
to the even terms. Sum these two lists separately and reindex one by this
bijection. They are additive inverses. This proves `repeated` and
`vanishes`, including in characteristic two.

**⟨1⟩4.** For the length version, an omitted permutation would extend the
list to $n!+1$ distinct elements. The [order proof](../../lean/Canon/CycleSymmetry.lean)
excludes that possibility. This gives `vanishes_of_length`. ∎

## Closing the contraction

**⟨1⟩5.** Let each permutation have an inner finite sum over the original
dummy assignments. For an assignment $z$ take the cut values $a_z$ and the
evaluation $f_z$, including all uncut factors. Distribute the finite sums.
For each fixed $z$ the inner alternating sum vanishes by ⟨1⟩3. Adding these
zeros proves `contracted`, with `four_dimensions` as the $n=5,d=4$ case.

**⟨1⟩6.** The cutoff is sharp for arbitrary readouts. If $n\le d$, choose an
injection $a$ and set $f(b)=1$ precisely when $b=a$, zero otherwise. Only
the identity permutation contributes. Its sign is positive, so the sum
equals one. This is `sharp`. ∎

The argument establishes the validity of dimension rows. Completeness of
a particular list of rows requires a separate rank or spanning argument.
The result also does not identify a parser's interpretation of a printed
row with its intended cut and reconnection.
