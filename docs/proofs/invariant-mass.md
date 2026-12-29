# Have we found every contraction?

A census can miss a diagram even when every diagram it prints is correct.
The most useful check is to count the labelled matchings represented by
the output. In derivative calculations one must do this **before** deleting
monomials with a minus sign in their stabiliser.

[Lean count](../../lean/Canon/PairCount.lean) ·
[Lean coverage](../../lean/Canon/InvariantMass.lean) ·
[Quartic specialisation](../../lean/Canon/QuarticCheck/Slots.lean)

## Statement

**H1.** There are $2m$ slots. An underlying contraction is a mate function
$M$ satisfying $M(M(i))=i$ and $M(i)\ne i$. A finite group $H$ of order $g$
acts on these functions. This may be a subgroup of a larger ambient group.

**H2.** A list of rows $(M_i,s_i)$ has pairwise inequivalent entries and
$s_i=|\mathrm{Stab}_H(M_i)|$. The sign is ignored when testing stabilisation.
A symmetry that fixes every slot still belongs to the group.

**Claim.** If $\sum_i g/s_i = (2m-1)!!$, every matching is equivalent to a
listed matching. Each division is exact. For $m=0$, the empty matching
accounts for one object.

## Proof

**⟨1⟩1.** There are $(2m-1)!!$ underlying matchings.

* **⟨2⟩1.** Label the slots bijectively by $[m]\times\{0,1\}$, where $[m]$
  has $m$ elements. Pair the two labels with the same first coordinate.
  Every mate function arises this way. Repeatedly remove a slot together
  with its distinct mate, ordering and orienting these pairs as we go.
* **⟨2⟩2.** The fibre of a fixed matching over one labelling is in bijection
  with permutations of the labels commuting with the flip. Such a permutation
  consists of any permutation of the $m$ pairs and one orientation bit per
  pair. Its order is $2^m m!$.
* **⟨2⟩3.** Count the $(2m)!$ labellings by these fibres. Cancelling
  $2^m m!$ gives the claim. `mate_size` works over any finite set of slots.
  `matching_size` transfers that proof to the packed four-slot tables.

**⟨1⟩2.** Row $i$ accounts for exactly $g/s_i$ matchings.

* **⟨2⟩1.** Choose one transporter for each image of $M_i$. Every group
  element giving that image is uniquely a stabiliser element followed by
  the chosen transporter. The stabiliser contains the identity.
* **⟨2⟩2.** Count the disjoint fibres by `Transversal.order_mul`. This gives
  both the quotient and the product equality in `orbit_mass`. The argument
  applies if the slot action has a kernel.

**⟨1⟩3.** Two rows cannot cover the same matching. A transporter from each
row to a common image would give a transporter between them by inverting
the second move, contradicting H2.

**⟨1⟩4.** By ⟨1⟩2–3, the union has the proposed mass. By ⟨1⟩1 it has the
size of the whole finite set. An omitted matching would increase that size
by at least one. This proves `matchings`. ∎

## Using the criterion

The derivative orders $(0,1,3)$ give $4+5+7=16$ slots and a mass of
$2\,027\,025$. The tail $(0,0,1,1)$ has $18$ slots and a mass of
$34\,459\,425$. These are counts of **all labelled pairings**. They include
disconnected products. The theorem `covers` also works for a restricted
census, provided one establishes its own total and shows every listed
orbit stays inside it. A count of connected, nonzero or linearly independent
invariants cannot be substituted for the full mass.

This is a theorem about rows with proved stabiliser sizes and separation.
A file of claimed orders whose divisions happen to add up is insufficient.
