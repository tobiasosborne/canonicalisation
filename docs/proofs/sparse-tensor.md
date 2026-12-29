# Signed graph order and written tensor replay

**Given** one valid [tensor context](tensor-model.md) and a product.
Every used kind must have the full unsigned symmetric group on its slots.
Ranks, grades, local characters and index types can vary across kinds.
Names, including repeated component labels, and ordered factors are allowed.
Write $X$ for the normal layout and $b_X$ for its orientation.

**Claim.** [The producer](../../src/tensor/sparse.rs) returns exactly one
structural representative per unsigned orbit, all signed transports to
it as one coset, the full signed stabiliser on the input frame, the
two group orders, and the sign relative to the written input. The sign
is zero exactly when a written negative loop exists. The representative
may differ from the lexical minimum.

## Reduction and lift

**⟨1⟩1. Fix the frame.** By the [written model](tensor-model.md)
and [layout argument](tensor-replay.md), keep ordered factors in order
and group the others stably by kind. This operation contributes $b_X$.
Frames agree on an orbit. Within this frame we may permute the copies
of each commuting kind, independently permute slots within factors, and
apply the typed dummy renamings and permitted flips.

**⟨1⟩2. Check local actions.** The full-action test from the slot solver
uses conjugates of transpositions. Connected transpositions generate
the symmetric group by swaps along paths. Otherwise compare the order
from listing, or a [stabiliser chain](chain.md) on the single rank, with
the factorial. All slots of a used kind have one type by validity and
transitivity. The only possible single-valued characters are trivial
and parity, since all transpositions are conjugate and generate.
Test the generators against the character fixed by an odd permutation.
For ranks below two only the trivial character is possible. Any
inconsistency means both signs occur over the identity, hence everywhere.
Retain one extra negative identity in that case, even if several kinds
are inconsistent. There is only one global sign bit.

**⟨1⟩3. Construct the incidence graph.**

> **⟨2⟩1.** Give the factor vertices the first colours in frame order,
> with equality exactly for exchangeable copies. Ordered places have
> private colours. In the general encoding, add one flag per slot,
> joined to its factor. Join the two flags of each contraction. Flag
> colours distinguish each fixed label, unrestricted pair ends, and
> the two polarities for an index type with no metric. Owner kind
> determines index type by ⟨1⟩2. A loop on a factor now joins two
> distinct flags. Parallel contractions likewise remain distinguishable.
>
> **⟨2⟩2.** An unsigned transport between products on this frame gives a
> colour-preserving graph isomorphism by acting on factors and flags.
> Conversely the images of vertices of the first colours give the factor
> map. Neighbourhoods give precisely the local slot bijections. Flag
> colours force fixed labels and any required polarities. The other
> edges force the entire image of each pair, including its orientation,
> since every end is used once. Together these are legal by ⟨1⟩1–2 and
> unique. In particular repeated occurrences of a component retain
> separate slots. Nullary factors retain their hidden labels.
>
> **⟨2⟩3.** With no names, exchangeable ends and a simple factor graph,
> suppress all flags. A flag is determined by the ordered adjacent pair
> of factors, so every isomorphism still lifts uniquely. The conditions
> of the shortcut are invariant under the admitted moves.

**⟨1⟩4. Read the representative.** Apply [graph canonicalisation](sparse.md).
List factors in canonical order and slots by canonical neighbour number
in the simple case, by canonical flag number otherwise. Give pairs
consecutive names within each index type in order of first use. Put
the even end first where exchanges are permitted, otherwise preserve
polarity. This reading uses only the canonical graph and the frame.
The assigned slots, factors and labels give an actual transport by
⟨1⟩1–3. Thus equivalent inputs have identical representatives.
Conversely equality gives a transport by composing the first map with
the inverse of the second, even for zero. Equal factors with no slots
remain present in this comparison.

**⟨1⟩5. Count.** The unsigned stabiliser is isomorphic to the graph
automorphism group by ⟨1⟩3. Lift its generators. Multiply the order by
two and add a negative identity precisely in the case of ⟨1⟩2. For the
whole action take one rank factorial per occurrence, one multiplicity
factorial per commuting kind, one pair-count factorial per type, and
a factor of two per pair admitting end exchange. These choices give
distinct moves because hidden factor labels, positions and visible labels
determine each of them. Multiply by the same sign-kernel factor.

**⟨1⟩6. Signs.** Multiply the parity of the permutation of odd factors,
the local parities on alternating rows, and minus for each reversed
antisymmetric pair. These contributions compose by the declared move
rules. For a route to the representative include $b_X$. At contradictory
local signs either choice is legal by ⟨1⟩2.

> **⟨2⟩1.** For a simple graph and uniform slot character $a$ (one for
> alternating), a stabiliser sign can be obtained without listing slot
> images. Count the sign on incidences twice. In vertex order an exchange
> of blocks of sizes $r,s$ contributes $rs$ inversions, so the block sign
> is the permutation sign on odd-rank vertices. In edge order whole pairs
> exchange evenly. The sign is the parity of the reversed edges. These
> are signs of conjugate permutations. Thus the product of all local
> signs is the XOR of these two bits when $a=1$, and zero when $a=0$.
>
> **⟨2⟩2.** Orienting edges by increasing vertex number is legitimate for
> an automorphism. Reorienting any subset changes reversal bits on that
> subset and its preimage, with even total effect. This applies also
> on the invariant subset with antisymmetric metrics. Combine ⟨2⟩1 with
> grade and metric by symmetric differences of invariant subsets.
> Rank-zero and rank-one rows can use either character. For mixed
> characters, general flags and transports to a new word, use the direct
> rule of ⟨1⟩6.

**⟨1⟩7.** All transports to the representative consist of one route
after an input stabiliser. Therefore both signs occur exactly if a
stabiliser generator is negative. By the signed [written equivalence](tensor-replay.md)
this is precisely the negative-loop criterion. The usual [cancellation
conclusion](signed.md) assumes no two-torsion in the interpretation. QED.

## What the Lean executable proves

**Given** the actual caller's `tensor-v1` file and a `sparse-tensor-v1`
witness. Replay targets commuting even kinds, no names and a common
symmetric dummy type. Reconstruction is designed for simple graphs and
adjacent transpositions in generator order or a transposition of the first
two slots and a left rotation as in `Graph::tensor`. Other presentations may
be refused. The checker uses the shared syntax and validity test and
never constructs the compiled action. The existing dense checker retains
its size guard.

**Claim** ([`Sparse.sound`](../../lean/Canon/SparseReplay.lean)).
On acceptance the input and the decoded representative are well typed,
the latter has exactly the displayed word, the reported transport sign
has a written derivation, and each loop sign has a written derivation
back to the input. A zero result proves both signed paths to the same
product. A surviving sign gives a path of that sign. Absence of the
other path, the choice of canonical representative and fullness of the
group use the paper arguments above.

**⟨1⟩1.** Propose the dummy substitution. For the pair with ends
$2i,2i+1$ find their owners $u,v$ and the label $y$ on the target factor
$p(u)$ paired to $p(v)$. Propose $i\mapsto\lfloor y/2\rfloor$ with
orientation $y\bmod2$. The proposal can fail. Every table is checked
before use.

**⟨1⟩2.** [`rename_written`](../../lean/Canon/SparseNames.lean) starts
with the identity table. An exchange of adjacent two-entry blocks
precomposes its lookup with the corresponding written pair swap.
Exchanging two entries of a block likewise precomposes with a metric
flip. Induct on the permutation of pair numbers and then on the list
of orientations. Therefore checking the pair permutation suffices to
admit the complete substitution as a positive written path.

**⟨1⟩3.** [`accepts_written`](../../lean/Canon/SparseRows.lean) checks
the vertex permutation, then compares each renamed factor with its
target. The proposed sequence of local indices is replayed with the
actual declared signed pulls. Induction lifts a path on one row under
any prefix and suffix. Induction on rows accumulates the signs. The
permutation of the target factors is undone by legal interchanges of
commuting even factors. No generator-presentation assumption enters
soundness.

For the rotation presentation, keep the current starting position of a
cyclic list. To exchange positions $i,i+1$, rotate until $i$ is at the
start, then use generator zero. Fill the row from the right so successive
exchanges often require just one rotation. Restore the origin at the end.
All emitted indices still pass through the same declared-pull check.

**⟨1⟩4.** Apply ⟨1⟩3 to the transport and to every stabiliser record.
Prepend and, for loops, append the normal-order permutations, which are
positive here. Check decoding by flattening the actual factor list.
Validity follows by preservation along written paths. If a checked loop
is negative, prepend it to the checked transport to obtain the opposite
sign. This is [`Verified.both`](../../lean/Canon/SparseReplay.lean). QED.

## A certified lower bound on the generated vertex group

**Claim** ([`Count.checked_bound`](../../lean/Canon/SparseOrder.lean)).
On acceptance there is an injection from a finite type of the reported
size into the vertex maps generated by the submitted loop permutations.
This bound requires no supplied order. It may be smaller than the order
of the subgroup. No upper bound on the full stabiliser follows from
this argument.

**⟨1⟩1.** Each loop passes the factor permutation test of the preceding
proof. Extend it to the naturals by the identity outside the factor
range. It is injective by distinctness within that range and separation
from the outside. A product of such maps remains injective and still
fixes every outside point. Thus distinct products differ inside the
vertex set (`Generated.outside`).

**⟨1⟩2.** Choose a point $x$ and an earlier prefix of the generator list
fixing it pointwise. Check the latter assertion on every retained
generator. Suppose $a$ distinct products $f_i$ of that prefix have
already been certified. Choose $b>0$ words $t_j$ in the current list
and check that the values $t_j(x)$ are pairwise distinct.

**⟨1⟩3.** All $ab$ maps $t_j\circ f_i$ are products of the current list.
Equality of two such maps implies equality of the indices $j$ by
evaluation at $x$ and ⟨1⟩2. Cancel $t_j$ by ⟨1⟩1, obtaining equality
of the indices $i$. Quotient and remainder by $b$ therefore give the
desired injection on $ab$ indices (`multiply`).

**⟨1⟩4.** Starting at the identity, apply ⟨1⟩3 by induction on a list
of levels. Invalid levels retain only the trivial bound of one. The
proposal maximises the product available from successively shorter
prefixes, using point orbits maintained by union by size. Breadth-first
paths supply candidate words. None of these heuristics is assumed
correct in `lower_sound`. For at most six vertices, instead test a
bounded list of products directly for distinctness on all vertices
(`small_sound`). This handles compressed generators of twin groups.

**⟨1⟩5.** The checker prints this computed bound next to the written
path result. Matching an independent full order supplies evidence that
no loop generator is missing. QED.

## What those vertex maps act on

**Claim** ([`Incidence.checked_iso` and
`checked_automorphisms`](../../lean/Canon/SparseIncidence.lean)).
Read the ordered factors directly. Vertex colour is the factor kind.
Two rows are adjacent if one contains an end and the other its mate,
where consecutive even and odd labels form a pair. The displayed
transport is an isomorphism for this relation, and the certified lower
bound counts distinct colour-preserving automorphisms of it.

**⟨1⟩1.** The substitution table is a permutation of the entire label
range. Indeed, ignore the orientation bits first and use the checked
permutation of two-entry blocks. Restoring each orientation merely
reverses a block. Lookup, extended by the identity outside the range,
is injective. Reading a block at indices $2i,2i+1$ proves that lookup
commutes with taking a mate, including on an absent block.

**⟨1⟩2.** After substitution the term is valid by `rename_written` and
preservation of validity. Induct on the successful declared pulls for
one factor. Each pull preserves its kind, validity and multiset of
labels. Induct on the list of rows. The permutation check and indexed
read from the shuffled target show that row $p(i)$ therefore has the
kind of $i$ and exactly the multiset obtained by applying the lookup
of ⟨1⟩1 to row $i$.

**⟨1⟩3.** A paired incidence in the source maps to a paired incidence
in the target by ⟨1⟩1–2. Conversely choose preimages in the two rows by
⟨1⟩2. Their images being mates forces the preimages to be mates by
injectivity and commutation. Thus `accepts_iso` works in both directions
without requiring a hypothesis about the proposal mechanism.

**⟨1⟩4.** Apply ⟨1⟩3 to the transport and to every loop. Permutations
and preservation of kinds and adjacency compose. Apply induction on
the generator words from the preceding proof. Distinct functions must
differ at a real row since each fixes all points outside the row range.
This proves the claim without relying on the Rust graph encoder. For
multiple edges the relation here records existence only. The full flag
encoding and uniqueness of unsigned lifts use the paper proof. QED.
