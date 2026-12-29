# Why the signed embedding is faithful

[Canon.Embedding](../../lean/Canon/Embedding.lean) ·
[Rust encoding](../../src/analysis.rs)

The word alone can hide a symmetry. A permutation of unused labels
fixes every entry of the word. A negative identity fixes every entry
even when all labels occur. To count automorphisms, keep both.

**Assume** a [valid problem](action.md) with $n$ positions and $m$
labels. Write $[k]=\{0,\dots,k-1\}$. An input generator has a
position lookup table $p$, a label table $q$ and a sign bit $b$.
Both tables are permutations of their declared domains. Write products
in application order. Define

$$
E(p,q,b)=p^{-1}\sqcup q\sqcup (s\mapsto s\oplus b)
$$

on the disjoint union $[n]\sqcup[m]\sqcup[2]$. Here $p^{-1}$ sends a
source position to its destination. On a signed word $(x,s)$ the move
has entries $q(x(p(i)))$ and bit $s\oplus b$.

**Prove** $E$ is a faithful action on points. Decoding recovers the
original data, the forward signed orbit equals the generated subgroup
orbit, and a negative generator of the full input stabiliser detects
exactly the cancellation case of a checked orbit answer.

## Finite tables

**⟨1⟩1. Establish the conversions.**

> **⟨2⟩1.** A valid word table determines a map $[n]\to[m]$ by
> lookup. Tabulation writes one value per input in ascending order.
> Lookup of a tabulation returns the original function, by extensionality
> on $[n]$. Tabulation after lookup returns the original list, by its
> length and all its entries (`read_tabulate`, `tabulate_read`).
>
> **⟨2⟩2.** A table permuting the range $[n]$ has valid entries,
> no duplicates and every value present. Its inverse maps a value to
> its unique index. Thus each lookup followed by the inverse, and
> each inverse followed by lookup, returns its input. By ⟨2⟩1,
> `Perm.ofTable` and `Perm.table` are inverse conversions
> (`Perm.table_ofTable`, `Perm.ofTable_table`). These arguments include
> the empty range.
>
> **⟨2⟩3.** Store the inverse of the position lookup as the position
> pushforward. Store the label lookup directly. Inverting the first a
> second time returns $p$, while the label and sign never changed.
> By ⟨2⟩2 the two conversions agree on all three fields (`decode_encode`,
> `encode_decode`). QED.

## Two actions of the same group

**⟨1⟩2. Establish the action on auxiliary points.**

> **⟨2⟩1.** Push positions and labels forward and XOR the sign bit.
> Composition is coordinatewise composition of permutations and XOR.
> Associativity, identity and inverses follow componentwise.
> Equality of two actions on all points gives equality on positions
> and labels by restriction. Evaluating at the positive sign point
> gives equality of the bits. Hence equality of the elements
> (`group`, `pointAction`, `faithful`).
>
> **⟨2⟩2.** Number the three blocks with offsets $0,n,n+m$. Their
> disjoint ranges cover $[n+m+2]$. Subtracting the appropriate offset
> inverts the numbering (`Point.index_ofIndex`, `Point.ofIndex_index`).
> Enumerating all numbered points therefore distinguishes identity
> (`mem_points`, `fixes_points`).
>
> **⟨2⟩3.** Conjugating ⟨2⟩1 by this numbering preserves products
> and inverses (`dense_mul`, `dense_inv`). At index $p(i)$ the
> position image is $i$, at $n+j$ the image is $n+q(j)$, and
> the final two entries exchange exactly for $b=1$ (`encode_position`,
> `encode_label`, `encode_sign`). Invert the first table, subtract
> $n$ in the second and inspect point $n+m$ to decode
> (`decode_images`). QED.

**⟨1⟩3. Establish the action on signed words.** At destination $i$
the preimage under the first block of $E$ is $p(i)$ by ⟨1⟩1.
The second and third blocks give exactly the label $q(x(p(i)))$
and bit $s\oplus b$. Use ⟨1⟩1 to convert back to lists (`step_eq`,
`decode_step`). Two consecutive lookups compose in reverse order
on positions and forward order on labels. This matches the product of
the point pushforwards in ⟨1⟩2 (`step_one`, `step_mul`).

## From paths to the subgroup

**⟨1⟩4. Prove the signed orbit equality** (`signed_orbit_iff`).

> **⟨2⟩1.** Encode the generator list without changing indices.
> Induct on a path of indices. The empty path acts by identity.
> At a valid head index use ⟨1⟩3 and induction on the remaining
> path. A missing index fails in both evaluations (`walk_encodeAll`).
> Every successful product lies in the generated subgroup by closure.
> This proves the forward implication.
>
> **⟨2⟩2.** For the reverse implication take the finite closed
> discovery tree supplied by [existence](existence.md). Its states
> are precisely the reachable states by [orbit checking](orbit.md).
> Equip each with its validity proof. The result remains duplicate-free
> and closed under the encoded generators by ⟨1⟩3.
>
> **⟨2⟩3.** Each generator acts injectively on this finite list,
> hence onto it. It follows that its inverse also preserves the list.
> Closure under products and inverses now gives closure under the full
> subgroup (`Schreier.closed_act`). Apply this to the root and forget
> the validity proof. QED.

**⟨1⟩5. Project and detect signs.**

> **⟨2⟩1.** Project the two sides of ⟨1⟩4 to words, retaining
> the group label as a witness. This gives `unsigned_orbit_iff`.
> Retaining just the returns to the input with bit one, use the
> [signed cancellation theorem](signed.md) to obtain `zero_iff`.
>
> **⟨2⟩2.** Let $U$ generate exactly the input stabiliser in the
> declared group. Any negative element of $U$ suffices by ⟨2⟩1.
> If every element of $U$ is positive, closure preserves positivity
> because sign is additive modulo two and inverse preserves the bit.
> Thus the whole stabiliser is positive. Decoding preserves the bit
> by ⟨1⟩1. This proves `odd_stabiliser_iff`. QED.

The proof concerns the declared signed tables. Preserving additional
physical symmetries requires representing them in the declared action.
In particular, a permutation of zero-slot factors needs occurrence
information outside a bare port table.
