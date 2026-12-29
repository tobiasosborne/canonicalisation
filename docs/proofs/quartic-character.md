# Character after imposing edge symmetries

**Assumptions.** Use the [canonical graph and local curvature module](quartic.md),
over the rationals. A connected block stores all its nonidentity vertex
automorphisms. Equal-sized repeated components occur consecutively, in
identical local order. A slot permutation acts on the three cyclic pairings
by the signed affine action of the quartic proof.

**Claim.** `Topology::curvature_dimension` computes the dimension of the
same quotient as `Topology::curvature_basis`, using only the graph and its
vertex permutations. All components, loops and multiplicities are included.

⟨1⟩1. We can impose the kernel of the map from flag to vertex permutations first.

- ⟨2⟩1. Over the rationals averaging over a finite group fixes the invariants,
  has image in the invariants by reindexing, and kills all differences.
  Subtracting the average expresses the residual as a sum of differences.
  Thus it identifies coinvariants with invariants.
- ⟨2⟩2. The flag kernel is normal. After averaging it, any two lifts act
  alike. The vertex group then imposes precisely the remaining equations by
  ⟨2⟩1 and the lift and kernel results of the [quartic proof](quartic.md).
- ⟨2⟩3. QED by ⟨2⟩2.

⟨1⟩2. The kernel leaves the following factors on a connected component.

- ⟨2⟩1. Four different neighbours give a free binary factor. A triple or
  quadruple edge gives a simultaneous action on its two endpoints. Number
  matched slots identically, placing the external singleton last in the
  triple case. Permuting the first three slots already induces every
  pairing permutation. In the two binary bases, invariance under the
  cyclic shift and a reflection forces the tensor coefficients to be
  `(2b,b,b,2b)`, by `Character.diagonal_invariants`. This line is fixed
  also under exchange of endpoints. No other nonsingle edge touches them.
- ⟨2⟩2. Otherwise a repeated pair of slots defines an axis `j`, the pairing
  containing that pair. The complementary pair defines the same axis.
  The two lines spanned by `e_j` and `e_{j+1} − e_{j−1}` have determinant
  two. A slot permutation transports the former with its sign and the
  latter without sign, by `Character.split` and `Character.transport`.
  Call these the odd and even choices.
- ⟨2⟩3. A loop reversal forces even. A double-edge transposition forces
  equal choices at its ends by `Character.constraints`. These equations
  are diagonal, so a connected set joined by doubles contributes a single
  even tensor if any vertex has a loop, and two choices otherwise. Exchange
  of two loops preserves the even line by ⟨2⟩2. These permutations exhaust
  the remaining kernel by ⟨1⟩1.
- ⟨2⟩4. QED by ⟨2⟩1–3. The implementation unions repeated nonloop pairs
  and removes every unit meeting a loop or a triple. Joining the two
  endpoints of a triple or quadruple is harmless because its factor is trivial.

⟨1⟩3. For each vertex permutation, `Factors::trace` computes its trace on
the factors of ⟨1⟩2.

- ⟨2⟩1. Preserve the ordinal of each occurrence among equal neighbours.
  The transported list sorts stably to the destination list. Its strict
  inversions give the local sign. For the double-edge units multiply
  these signs over the unit for the odd choice by ⟨1⟩2. For simple vertices
  the ranks of the first two neighbours specify the translated axis by
  `affine_slots`. The signed pairing matrices act on every pairing,
  including the dependent third, by `Character.pair_action`.
- ⟨2⟩2. In the diagonal sum on tensor words, each cycle of factors has its
  own independent labels. Summing over the intermediate labels around
  that cycle multiplies its successive matrices in pushforward order.
  Summing on the starting label then takes their trace.
- ⟨2⟩3. On a simple cycle the composite has trace zero for negative sign,
  two for positive sign and zero translation, and minus one otherwise
  by `Character.composite` and `Character.cycle_trace`. On a cycle of
  double-edge units its trace is one plus the product of odd signs,
  the same rule with zero translation. Trivial factors give one by ⟨1⟩2.
- ⟨2⟩4. QED by ⟨2⟩1–3, multiplying the independent sums. The least
  vertex of each unit is a representative. Mapping that vertex and taking
  the new representative gives the induced permutation.

⟨1⟩4. Adding the identity trace and dividing by the connected vertex order
gives the dimension by ⟨1⟩1, ⟨1⟩3 and the trace of an idempotent.
A generator list alone would be insufficient for this step. The stored
ties moving a vertex inside its block exhaust that block's nonidentity
permutations. Swaps with a different block move the first vertex out of it.
The bound `12! · 2^12` on the absolute sum fits a signed 64-bit integer.

⟨1⟩5. For `m` identical connected components of dimension `d`, first take
their internal invariants by ⟨1⟩1 and ⟨1⟩4. Permuting the components
permutes the tensors of the same basis. The sums on their disjoint orbits
form a basis indexed by multisets of size `m` on `d` letters. Separators
between the letters give `choose(d+m−1,m)` choices when `d>0` and there
are no choices for `d=0,m>0`. Appending copy `m` thus multiplies by
`(d+m−1)/m`, an exact division after multiplication, also when a previous
factor vanishes. The running dimension is bounded by the unsymmetrised
binary tensor dimension, so before division it is at most `12 · 2^12`.
Scanning from the first unused vertex to the furthest neighbour seen
finds exactly one component by contiguity and connectedness.

⟨1⟩6. QED by ⟨1⟩4–5 and the empty product one.

[Character.lean](../../lean/Canon/Quartic/Character.lean) checks the
matrix identities, parity conditions and cycle calculation. The passage
between graph components and these factors, the multiset argument and
the implementation of union, sorting and permutation iteration above
are analytic. [The atlas tests](../../tests/quartic.rs) compare with
full frequency traversal on individual graphs. Global totals provide a
separate check and cannot detect compensating local errors.
