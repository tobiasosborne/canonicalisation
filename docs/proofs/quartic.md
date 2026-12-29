# Quartic topology and metric curvature reduction

[Interface, runs and files](../quartic.md) · [Lean entry point](../../lean/Canon/Quartic.lean)

**Assume** $n$ commuting identical factors, four labelled flags on each
and an unoriented perfect matching of the $4n$ flags. The allowed
pushforwards form $S_4\wr S_n$. Coefficients are rational. Work in the
formal stable contraction space, with no identities from a particular
metric dimension. A scalar factor has trivial slot action. A Riemann
factor is antisymmetric within each pair, symmetric under pair exchange
and satisfies the algebraic cyclic identity.

**Prove**

* **G** The streamed upper triangles index all scalar orbits exactly
  once. A successful transport sends each input pair to a representative
  pair. The stated group and order include all flag symmetries.
* **F** For each triangle the signed frequency moves compute a basis
  of the curvature coinvariants. A consistent orbit contributes one
  dimension over the splitting field. Conjugation gives an explicit
  rational basis and exact coordinates.
* **M** The optional ordinary masks yield a basis of single contractions.
  The two-sided inverse test suffices to check a proposed choice.

The named results below are in `Canon.Quartic`. The proofs of the
Rust traversal and bit layout are analytic. Lean checks the mathematical
criteria, the indicated executable reference calculations and the
conditional algebraic results. The [separate atlas checker](../../lean/Canon/QuarticCheck/Atlas.lean)
checks graph coverage. These scopes matter when applying the results
to a particular compiled run.

## G. Matchings and the row traversal

**⟨1⟩1. Identify the scalar orbits.** Let $m_{ij}$ count the edges with
endpoints $i,j$, including loops once, and extend symmetrically. Then
$m_{ii}+\sum_j m_{ij}=4$ (`fourRegular_iff`). The diagonal is repeated
in the degree sum because a loop consumes two flags.

> **⟨2⟩1.** A flag transport induces a vertex permutation preserving the
> edge multiplicities. Conversely, given such a vertex permutation,
> pair off the edge lists between corresponding endpoints. Use either
> orientation on each loop. Distinct flags are used exactly once. This
> gives a lift preserving the mate word in the sense
> $p(m(i))=m'(p(i))$. The producer's first-unused choice is always
> available because the two edge lists have the same size.
>
> **⟨2⟩2.** An automorphism fixing the vertices permutes edges within
> each family, and can independently flip each loop. These choices
> determine and exhaust the kernel. Adjacent exchanges within a family
> generate its symmetric group by moving each required edge to the head
> in turn. Use a flip on each loop. In the canonical matching, edges
> of a family occupy consecutive slots in matching order. In the case
> of loops move consecutive two-slot blocks.
>
> **⟨2⟩3.** Two lifts differ by a member of this kernel (`fibre_lift`).
> Thus any lifts of vertex generators together with ⟨2⟩2 generate all
> flag automorphisms, and the order is
> $$
> A=|\mathrm{Aut}_{V}|\, 2^{\sum_i m_{ii}}\prod_{i\le j}m_{ij}!.
> $$
> The orbit has size $24^n n!/A$. Summing those sizes over distinct
> classes gives $(4n-1)!!$ exactly when they cover all matchings.
> The latter number follows by choosing the partner of the first free
> flag, then recurring on two fewer flags.

**⟨1⟩2. Order connected graphs.** Read the upper triangle by rows,
diagonal first. Maximise it lexicographically over vertex labellings.
A prefix of chosen vertices partitions the suffix into ordered cells
of identical columns on the completed prefix.

> **⟨2⟩1.** The next pivot must come from the first cell. An earlier
> distinction between two cells has already fixed their order.
> For a given pivot, arrange its remaining entries decreasingly within
> each cell. `cell_maximum` proves that every different arrangement
> loses irrespective of the tail. The only ties permute equal entries.
> Refining each cell by multiplicity in descending order therefore
> records exactly all maximising orders conditional on that pivot.
>
> **⟨2⟩2.** Start with one cell and apply ⟨2⟩1 successively. Every
> global maximum remains reachable. A rival with a larger row after
> equal previous rows beats the incumbent for every completion, by
> `first_difference`. An inferior rival can never win. `branch_bound`
> justifies applying this test independently in each branch. The
> maximum key is unique by `maximum_unique`.
>
> **⟨2⟩3.** On a fixed graph the external canonicaliser keeps the
> greatest prefix and resets the best tail to zero on improvement.
> Every multiplicity is nonnegative, so this cannot discard a better
> completion. The terminal ties are exactly the orders giving the
> winning triangle. Relative to one winning order these are precisely
> its vertex automorphisms by ⟨1⟩1.

**⟨1⟩3. Generate connected maxima directly.** The generator fixes the
identity order and chooses entries satisfying ⟨1⟩2. Each step fixes
one row after all smaller indices.

> **⟨2⟩1.** For vertex $k$, subtract incidences to the prefix. Choose
> each feasible loop count and spend the remaining flags on later
> vertices in nondecreasing endpoint order. Check the residual capacity
> of each destination. Within the same cell never exceed the preceding
> entry. Thus every permitted multiplicity vector has just one
> construction path. If the leading diagonal is zero all later loops
> are forbidden. In that case the first off-diagonal entry also bounds
> every edge multiplicity, since either endpoint could be the initial
> pivot. With a nonzero leading diagonal only its loop bound is used.
>
> **⟨2⟩2.** A connected completion must have an edge from any nonempty
> proper prefix to its suffix. If any such edge exists, the first
> remaining column is nonzero on the prefix by ⟨1⟩2. Conversely a
> nonzero column there joins the next vertex to the already connected
> prefix. Rejecting when the next vertex still has four unused flags is
> therefore exact. The check is vacuous at the final row.
>
> **⟨2⟩3.** For every first divergence from the identity, suspend one
> rival per alternative pivot in that first cell. Its earlier rows tie.
> When the pivot's original row becomes available, use ⟨1⟩2 to compare
> the maximal next row. If it ties, extend to each pivot in the next
> first cell. Recurse immediately on known rows, otherwise enqueue on
> the required vertex. Each chosen pivot is distinct. At depth $d$
> of this comparison, at least $d$ original rows are known, so the
> identity key being compared is available. The computed row depends
> only on the chosen original row and the prefix cells. A suspension
> therefore cannot change its value. Saving stack lengths on entry
> and truncating them on return removes exactly the rival extensions
> specific to that branch.
>
> **⟨2⟩4.** By induction on the first divergence and the tied prefix
> length in ⟨2⟩3, every possible winner is considered. A strictly
> superior prefix rejects, and no maximum is rejected. At a terminal
> row no suspensions remain. Every tied complete order is an
> automorphism by ⟨1⟩2. The identity is counted separately. Together
> with ⟨2⟩1 and ⟨2⟩2 this proves exact connected enumeration.

**⟨1⟩4. Assemble components.** Sort components by decreasing size and
then decreasing maximal triangle. Any isomorphism maps components
bijectively to isomorphic components. Conversely compatible component
isomorphisms combine into a global one by disjoint union. Thus the
sorted multiset determines the class. Generate successive components
from a suffix of the ordered cache, retaining the chosen element for
repetitions. A component larger than $n/2$ occurs at most once and must
come first, so stream it directly. The empty multiset gives one empty
matching. Each copy of a repeated component contributes its internal
group and a factor equal to its new multiplicity. Adjacent identical
block swaps generate every exchange by ⟨1⟩1. This proves G, including
the order and all exchanges. To reopen an atlas triangle, check all
valences by ⟨1⟩1 and form its sorted matching. Canonicalise that
matching by ⟨1⟩2 and the component rule here. Equality of the resulting
matrix and the input is necessary and sufficient for this to be the
atlas order, by uniqueness in ⟨1⟩2. The sorted flag word then agrees
as well. No basis mask needs transport.

**⟨1⟩5. Independently reconstruct the moves.**
The Lean basis checker appends each unused vertex image agreeing on
every previous incidence and the diagonal. `partial_cons` is exactly
this local test on the reversed image list. Induction on prefix length
gives `extensions_exact`. Distinct heads or distinct tails give distinct
lists (`extensions_nodup`). At full length, $n$ distinct values below
$n$ are a permutation. Symmetry of the matrix determines the other
triangle. Thus this independent search computes the vertex group order.

> **⟨2⟩1.** Retain one permutation per first moved index and image.
> `select_keys` shows that all keys survive. Given a group element,
> strip the representative with that key on the right. The residue
> fixes one more index, by `Chain.IsSubgroup.strip_iff`. Induction on
> the number of unprocessed indices gives `first_moved_generates` for
> a faithful base. The ordered vertex set is such a base. The Rust producer also uses
> this reduction within connected blocks. Keys of different blocks
> use different first vertices. A block exchange moves its first
> vertex outside its block and hence cannot be mistaken for an
> internal move. The adjacent exchanges have distinct keys.
>
> **⟨2⟩2.** Lift by maintaining the ordinal index among flags with
> each neighbour and check every resulting move against the matching.
> This preserves corresponding parallel edges and the two consecutive
> ends of each loop. Add all within-family exchanges and loop flips.
> By ⟨1⟩1 and ⟨2⟩1 these generate the required flag group. This
> identification of the executable array operations is analytic.

## F. Curvature and the phase forest

**⟨1⟩1. Split by topology.** Before imposing moves, take one tensor
product of local slot modules per matching. Slot and vertex moves
transport summands within a scalar orbit. Pick a representative and a
transport from each matching to it. Two choices differ by a stabiliser
element by G⟨1⟩1. Their maps into the representative's coinvariants
agree. Inclusion gives the inverse on the quotient because each transport
is one of its identifying relations. Local Bianchi relations hold inside
each summand. Hence the global space is
$$
\bigoplus_G (W^{\otimes n})_{\mathrm{Aut}_{\rm flag}(G)}.
$$
This also proves independence of the input transport used in reduction.

**⟨1⟩2. Prove the local Fourier rule.** Write $e_0=R_{abcd}$,
$e_1=R_{acdb}$, $e_2=R_{adbc}$. There are three unordered pairings.
Each oriented representative is even relative to $abcd$. Exchanging
pairs is even, and reversing one pair is odd. The sign of any map
between representatives therefore equals the slot parity. The cyclic
relation is $e_0+e_1+e_2=0$, so $e_0,e_1$ freely specify the local
symbol (`bianchi_iff`). The signed permutation of three pairings
modulo this sum has trace $2,0,2,-1,0$ on types
$1^4,2\,1^2,2^2,3\,1,4$, respectively. Indeed the trace before
subtracting the sum line is the signed number of fixed pairings.
This is the character of the two-dimensional $(2,2)$ module.

> **⟨2⟩1.** Number the slots $0,1,2,3$. For two images in one pair
> the XOR of their low two bits is the partner of zero in the induced
> pairing (`affine_slots`). The three possible pairings have constant pairwise XOR
> $1,2,3$, respectively. The checker instead locates slot zero and
> reads its partner directly. Each transposition interchanges two
> pairings, hence pairing parity equals slot parity. The induced map
> on $j\in\mathbb Z/3$ is $j\mapsto a+tj$ where $t=\pm1$ is that
> parity and $a$ is the image of zero. It sends $e_j$ to $t e_{a+tj}$.
>
> **⟨2⟩2.** Over $K=\mathbb Q[\omega]/(1+\omega+\omega^2)$ put
> $E_s=\frac13\sum_j \omega^{-s j} e_j$ for $s=\pm1$. Thus
> $e_j=\omega^j E_+ + \omega^{-j}E_-$. The constant frequency
> vanishes by Bianchi. `forward_inverse` and `inverse_forward`
> prove both directions over rational pairs. `Tensor.tensor_inverse`
> proves the corresponding result for every tensor power by undoing
> the local binary changes in reverse order.
>
> **⟨2⟩3.** Substitute $k=a+tj$ in ⟨2⟩2. The resulting image is
> $t\omega^{st a}E_{st}$ (`intertwines`). Multiply the phases and
> permute the factors. Consequently a flag generator sends each
> frequency word $x$ to $pE_y$ where $p=\pm\omega^k$. Zero bits
> represent $+1$. The exponent adds $a$ on a positive output bit and
> $2a$ on a negative one. Exactly the reflected slots contribute
> minus signs. This explains the two population counts and the
> reflection mask in the producer.
>
> **⟨2⟩4.** Split a frequency mask at six input bits. For each half
> initialise the empty word with zero contribution. When adding a bit,
> append the old contributions shifted by the one-bit term and add
> the zero-bit term to the old entries (`doubleTable_get`). By induction
> on those bits the index selects exactly the contributions in ⟨2⟩3.
> Target positions are distinct, so the two output masks add with
> no carry into the exponent stored above the low twelve bits.
> Six positions contribute at most 24 to each half exponent. Thus
> `packed_add` recovers the exact mask and exponent modulo three.
> The reflection sign is independent of the word.

**⟨1⟩3. Solve one monomial orbit.** A functional $f$ on the quotient
obeys $f(x)=p f(y)$ on every generator edge from ⟨1⟩2.
A root has label 1. Propagate $\ell_y=\ell_x/p$. Use the first path
and compare every further proposal. The finite permutation generators
have inverses given by positive powers, so the forward orbit is the
whole orbit.

> **⟨2⟩1.** The checker verifies a descending parent height, a
> matching equation on each tree edge, and root preservation and
> bounds on **all** edges (`check_iff`). `transitions_eq` proves
> that the lookup cache has the original action. Induction on height
> gives $f(x)=\ell_x f(r_x)$, a genuine root and unit root label
> (`follow`). The producer can use a FIFO and the checker can choose
> a different tree.
>
> **⟨2⟩2.** A conflicting edge yields $p z=q z$ with distinct units
> and $z=f(r_x)$. `collision` proves $z=0$, then `killed` and
> ⟨2⟩1 kill every value in the orbit. Such an orbit must still be
> traversed to avoid emitting a second root.
>
> **⟨2⟩3.** If the labels agree, any root value extends by the formula
> of ⟨2⟩1. This extension satisfies all edges and evaluates at the
> prescribed root (`freely`, `root_value`). Thus each consistent
> orbit contributes exactly one independent direction. `normal_form`
> is both implications. `live_iff` identifies the executable test.
>
> **⟨2⟩4.** For $\sum_x c_x E_x$, accumulate
> $z_r=\sum_{x:r_x=r}c_x\ell_x$ on each consistent root. Evaluation
> at any admissible $f$ is $\sum_r z_r f(r)$ by distributivity
> (`reduction`). Choosing a single root value 1 and every other
> value zero recovers that coefficient (`probe_value`). Thus equality
> of these surviving coefficients is necessary and sufficient
> (`reduction_exact`). This is equality modulo the relations because
> a linear functional on a finite-dimensional quotient separates
> any nonzero vector by extending it to a basis.

**⟨1⟩4. Return to rational coordinates.** Conjugation sends $\omega$
to $\omega^2$ and $E_x$ to the complementary word $E_{\bar x}$. By
⟨1⟩2 it commutes with the action, so complements of inconsistent
orbits are inconsistent, and complements of consistent ones are
consistent. Select the least word of each union with its conjugate.
Write $X$ for that representative.

> **⟨2⟩1.** For two distinct conjugate orbits, a rational vector in
> this block has the form $zX+\bar z\bar X$. Its rational coordinates
> are the two entries of $z=a+b\omega$ in the basis
> $\mathrm{Tr}(X),\mathrm{Tr}(\omega X)$, where trace adds the two
> conjugates. See `pair_descent`, `trace_pair` and `trace_expansion`.
> This justifies skipping the partner traversal in Rust.
>
> **⟨2⟩2.** For a single orbit let $\bar X=\eta X$ with
> $\eta=\pm\omega^k$. A rational coefficient must satisfy
> $z=\eta\bar z$. Set $\lambda=\omega^{-k}$ for plus and
> $\lambda=(1+2\omega)\omega^{-k}$ for minus. `descent` proves this
> line consists exactly of $q\lambda$, where $q$ is the constant
> entry of $z\omega^k$. The basis is
> $\frac12\mathrm{Tr}(\lambda X)=\lambda X$ in the quotient.
> `real_root` and `trace_self` give the corresponding functional
> identities. In particular integral input coefficients yield integral
> coordinates in this normalisation.
>
> **⟨2⟩3.** `descriptor_iff` selects exactly the surviving roots,
> dropping a conjugate when its partner has the smaller root.
> `verifyBasis_iff` checks the matrix, order, every generated fixer,
> the phase forest and the full ordered descriptor list. In the
> executable discovery loop a previously unseen word is marked at
> insertion. At most $2^n$ pops per orbit are required. The first
> unseen index in increasing order is its least word.
>
> **⟨2⟩4.** To expand a basis vector, replace $e_2$ by $-e_0-e_1$ in
> ⟨1⟩2. A local numerator at frequency $s$ then has coefficients
> $1-\omega^s,\omega^{-s}-\omega^s$. Multiply these binary choices
> and the descriptor multiplier. Apply the scalar trace $2a-b$
> and divide by $3^n$ and, precisely in ⟨2⟩2, by two. This yields
> ordinary contraction masks. Conversely transform the input pairing
> word by ⟨1⟩2 and apply ⟨1⟩3. By ⟨2⟩1 and ⟨2⟩2 these are inverse
> on the quotient, proving F.

## M. Independent ordinary contractions

**⟨1⟩1. Build the coordinate matrix.** List the $2^n$ binary pairing
words by increasing mask. Let $P$ have their F-coordinates as columns.
F⟨1⟩2 and F⟨1⟩4 give full row rank $d$. Scan columns in order,
taking a nonzero pivot in the unused rows when possible. Swap it into
the next pivot row. Clear the column in every other row by replacing
$a$ by $(p a-v b)/g$, where $b$ is the pivot row, $p$ its nonzero
pivot, $v$ the entry to clear and $g$ the positive gcd of the result.

> **⟨2⟩1.** Full row rank forbids a zero resulting row. The pivot
> row remains available. The replacement is invertible over the
> rationals (`Ordinary.clear_iff`). Earlier pivot columns remain
> diagonal because the new pivot row vanishes there.
>
> **⟨2⟩2.** Hence column dependence is unchanged. Earlier rejected
> columns lie in the previous pivot span, and each accepted column
> increases its dimension by one. Full row rank ensures $d$ pivot
> columns. Dividing each final row by its entry at its own pivot
> makes the pivot submatrix the identity. The other entries are then
> precisely the coordinates in the selected monomial basis.
>
> **⟨2⟩3.** A third pairing contributes $-(e_0+e_1)$. Expand only
> these positions by visiting every subset of their bit mask. The
> overall sign is the parity of the number of third positions times
> the input transport sign. Sum the integer entries before dividing
> by the row's pivot and reducing the fraction by gcd.

**⟨1⟩2. Check any claimed choice.** Reconstruct the binary words'
Fourier coefficients by F⟨1⟩2 and F⟨1⟩3. Compute the $d$ entries of
each proposed pivot by F⟨1⟩4. Write these rows as $A=P_{\rm pivots}^T$.
Reconstruct a candidate inverse $B$ by rational elimination. Check
$AB=BA=I$ entry by entry (`Ordinary.checkInverse_iff`).

> **⟨2⟩1.** Exchange the two finite summations (`Ordinary.exchange`).
> Each product identity implies the corresponding composition acts
> as the identity on every coordinate vector (`Ordinary.inverse_apply`).
> Thus the linear system has the indicated unique solution
> (`Ordinary.ordinary_exact`). Transposing both identities gives
> the inverse for the original column convention.
>
> **⟨2⟩2.** `Ordinary.verify_exact` combines this criterion with
> matching lengths, mask bounds and the reconstructed basis checks.
> This verifies any independent choice, including the first one
> supplied by ⟨1⟩1. The proof does not require the witness-producing
> elimination to succeed. A missing inverse rejects.

**⟨1⟩3. Bind each presentation to its graph and require coverage.**
`Certificate.row_iff` requires the matrix to round-trip to the input
triangle and the length of the selected presentation to equal the
independently checked dimension. It applies the corresponding
`verifyBasis` or `Ordinary.verify` to this same matrix and order.
By induction on streamed rows, `Certificate.stream` obtains both the
individual checks and the exact list of graph entries. Applying
`QuarticCheck.complete_sound` to the final coverage test gives
`Certificate.accepted`, including the dimension of the global rational
invariant space via `QuarticCheck.Atlas.dimension`. Missing or repeated
orbits cannot be covered
by reporting correct dimensions for only the remaining rows.

**⟨1⟩4. Bounds and QED.** The explicit solver accepts $n\le12$.
There are at most 48 flags and twelve three-bit entries in a packed
row. Both $24^{12}12!$ and $47!!$ fit `u128`. The frequency table
uses at most 4096 words. Each unit has coordinates of magnitude at
most one. In expansion, multiplication by either local numerator
increases the maximum absolute coordinate by at most three. With
initial magnitude at most two and final trace bounded by three times
that magnitude, $6\cdot3^{12}$ fits `i32`. Ordinary conversion accepts
$n\le9$. A difference of two signed 64-bit products lies strictly
between $-2^{127}$ and $2^{127}$. A primitive row outside signed 64-bit
storage returns an error. At most 512 entries contribute to a final
numerator, so the signed 128-bit sum and denominator normalisation
fit. All searches are finite by increasing vertex or row count, by
decreasing remaining flags, or by marking unseen frequencies. No
resource failure supplies a valid partial basis. This closes M.
