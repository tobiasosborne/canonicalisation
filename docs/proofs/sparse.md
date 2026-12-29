# Sparse graph labellings, including two large reductions

**Claim.** For a finite simple undirected graph $G$ with numerical vertex
colours, [the Rust algorithm](../../src/sparse.rs) returns a bijection $p$
onto a graph $C(G)$ in nondecreasing colour order, generators on the input
vertices and their exact group order. The group is $\mathrm{Aut}(G)$.
For every colour-preserving isomorphism $G\to H$, $C(G)=C(H)$, with literal
equality of colours and sorted adjacency lists. The converse follows by
composing one labelling with the inverse of the other.

The algorithms below define the choice of representative. Vertex maps
act forwards. This order is separate from the least tensor word. Search
has no budget and can be exponential. All arguments assume sufficient
time and memory. No numerical graph fingerprints serve as equality tests.

## Individualisation and equitable refinement

**⟨1⟩1. Define an equivariant tree.** [The search](../../src/sparse/ir.rs)
orders the initial cells by colour, optional invariant, then degree.
Refine by the following rule. Pick an ordered nonsingleton cell after
refinement, branch on every vertex in it, put that vertex alone before
its former companions, then refine again. Stop at a discrete partition.

> **⟨2⟩1.** A cell is a contiguous interval, identified by its right
> endpoint. Initially push all cells in order. Pop the stack and split
> each affected cell in increasing endpoint order by decreasing counts
> of neighbours in the popped cell. Compute all counts before splitting.
> Ties in vertex storage order are immaterial. The untouched suffix
> retains its old endpoint.
>
> **⟨2⟩2.** On splitting a pending cell, leave its suffix pending and
> push the other pieces in order. For an inactive cell push all pieces
> except a largest, breaking ties by greatest endpoint. This works even
> when the splitter splits itself. On individualisation after a completed
> refinement, push only the new singleton.
>
> **⟨2⟩3.** To see sufficiency, express indicators of all current cells
> as sums and differences of indicators of pending or already processed
> sets. Splitting preserves this invariant by subtraction of the other
> pieces from the old set. At termination counts to every processed set
> are constant on every final cell, since later operations only refine.
> By linearity so are counts to every final cell. Termination follows
> from the bound on splits and finite pushes per split.
>
> **⟨2⟩4.** For cell $S$ let $a$ count cells which a representative of
> $S$ meets partially. This is independent of the representative by ⟨2⟩3.
> Maximise $\min(a^4,\mathrm{usize}_{\max})/|S|$, preferring smaller
> cells and finally earlier intervals. Products for comparison fit in
> 128 bits on supported targets. The ordered intervals, split records
> and target choice commute with any isomorphism, inductively by ⟨2⟩1–3.
> Each branch increases the cell count. Thus the finite tree is equivariant.

**⟨1⟩2. Order leaves.** Record each proper prefix piece extracted during
refinement by (splitter endpoint, old endpoint, piece endpoint, count).
Concatenate these records down the path, omitting root refinement.
Minimise the pair of trace and concatenated sorted adjacency rows in leaf
order lexicographically. Row boundaries are fixed by ⟨1⟩1, since vertices
within each initial cell have equal degree. Colours are likewise fixed.
Tied leaves therefore give the same graph. By equivariance, the whole
set of leaf keys is unchanged by renaming the input.

**⟨1⟩3. Justify pruning.** Retain both the best key so far and the first
leaf, which may cease to be best.

> **⟨2⟩1.** A trace strictly greater than the best complete trace stays
> greater on extension. Cut here only when it also fails to be a prefix
> of the first trace. Thus neither a minimum nor a copy of the first
> leaf can be lost to this test. Testing after each splitter is sufficient.
>
> **⟨2⟩2.** Matching the first leaf gives a true automorphism by ⟨1⟩2,
> mapping vertices in corresponding leaf positions. It maps the entire
> path to the new path. Indeed the target cell and the singleton's
> position inside it are forced at each step by ⟨1⟩1, and refinement
> never reverses cells. Retain the automorphism. At the first departure
> from the initial path, the two child subtrees correspond under this
> map. The first is finished already, so leave the second immediately.
>
> **⟨2⟩3.** At any node, generators individually fixing its path preserve
> its target cell. Join the indices of every point and its image, keeping
> the least index as root. A nonroot child is equivalent to an earlier
> child under a product of the recorded generators and inverses. The
> earlier subtree has been visited or is itself covered by a still
> earlier subtree. Discovery of new generators can only merge classes.
>
> **⟨2⟩4.** Induction over these replacements shows that they preserve
> the minimum and account for all occurrences of the first leaf up to
> recorded automorphisms. Together with ⟨1⟩2 this proves canonicality.

**⟨1⟩4. Count the full group.** Work up the path to the first leaf.
At a leaf its pointwise path stabiliser is trivial by equivariance and
discreteness. Suppose the first child's stabiliser has already been
generated. An automorphism fixing the parent path sends the first child
to one admitting a copy of the first leaf. By ⟨1⟩3 such a child is
joined to the first by recorded automorphisms individually fixing the
parent path. Conversely every such join is a real orbit relation.
The root class of index zero therefore has exactly the required orbit
size. Composing with an inverse orbit representative leaves an element
of the first child's stabiliser. This proves generation by induction and
the order by multiplication of the orbit sizes. QED.

**Lean scope.** [`SparseSearch`](../../lean/Canon/SparseSearch.lean)
formalises the global coverage argument independently of the search
data structures. Number the leaves of the complete tree in traversal
order. A `Reason` for one leaf is one of the local facts below.

- A visit respects the final incumbent, and a tie with the first leaf
  was recorded or has the same vertex list.
- A cut has a prefix strictly greater than the trace of some earlier
  leaf. This prefix fails the prefix test against the first trace.
- A symmetry relates the leaf to an earlier one with the same key and
  a word in the recorded permutations mapping the vertex lists.
  In a finite permutation group inverse edges of a path can be
  replaced by positive powers.

`Run.cover` uses strong induction on the leaf number. Even the earlier
leaf justifying a cut can itself be covered indirectly. The result gives
both the global minimum and words accounting for every tie with the
first leaf. `minimum` proves that runs with the same set of full-tree
keys return identical minimum keys despite different pruning choices.
`full` uses equivariance at just the first leaf. Its vertex list contains
every vertex, so equality of mapped lists gives equality of the maps on
the graph. With valid generators this proves exact generation of the
factor incidence group. These are conditional theorems. The local
reasons, equivariance of refinement, order multiplication and connection
to the concrete traversal use the paper arguments. A compact signed
witness does not include this full-tree coverage evidence.

## Two decompositions

**⟨1⟩1. Components.** Isomorphisms preserve paths in both directions.
Solve each component in local coordinates and sort by its canonical
graph. Concatenate canonical orders, then stably group by colour.
Permuting identical copies gives the same labelled graph. A class of $r$
copies of $D$ contributes $r!|\mathrm{Aut}(D)|^r$ by the choice of
component bijection followed by independent internal maps. A transposition
and a long cycle generate the copy permutations by conjugation to adjacent
transpositions. The internal generators of just one copy suffice by the
same conjugation. Empty products give order one.

**⟨1⟩2. Twins.** Declare two vertices equivalent when their exchange
preserves the graph. Transitivity follows by conjugating exchanges.
A pair of twins has equal colour and equal open neighbourhoods if
nonadjacent, equal closed neighbourhoods otherwise. Both tests are
sufficient. Every class is complete or independent, and connections
between distinct classes are complete or absent, by all the exchanges.

**⟨1⟩3.** Colour the quotient by original colour, size and internal edge
bit. Every quotient symmetry lifts by matching list positions, and the
kernel is the independent product of symmetric groups on the classes.
Multiply all their factorials into the quotient order, generating the
internal groups on one class per quotient orbit. Expand in canonical
quotient order. By ⟨1⟩2 the internal orders are irrelevant.
These are the two operations in [product.rs](../../src/sparse/product.rs).
QED.

## Tetrahedral gates on cubic graphs

**⟨1⟩1. Recognise an invariant partition.** In a connected cubic graph
enumerate every subdivided tetrahedron, each edge subdivided once.
[Start](../../src/sparse/cfi/gates.rs) at the least branch vertex. Its
three neighbours fix the three subdivisions incident to it. Try every
other endpoint of those edges, both assignments of the next two edges,
and check the forced sixth subdivision, all incidences and distinctness.
Each embedding as an edge set is reported once. Require that the complete
list partitions the vertices. Failure anywhere falls back to general
search.

**⟨1⟩2.** In each gate the three opposite edge pairs give ports. Each
subdivision vertex has one remaining edge, necessarily to a subdivision
vertex. Check that the two ends of each port are matched bijectively
to those of one other port. Require constant colour on each set of four
branch vertices and on each port separately. These tests are intrinsic.

**⟨1⟩3.** Choose zero at each port on the side incident to the first
branch vertex. The branch vertices then have precisely the four even
triples as their incidences. A gate bijection acts by a port permutation
and a turn bit per port. It preserves those four triples exactly when
the three turn bits sum to zero modulo two. In that case the four
branch images are forced. Each link has a bit $b$ describing whether
it matches equal or opposite ends.

**⟨1⟩4.** Label the quotient of gates and links by ⟨1⟩1–4 of the search
proof. For simple bases with uniform port colour within each gate, the
other endpoint names each port uniquely. Otherwise make ports explicit
vertices with their own colours and a separate sort from gates. Join
them to their gate and mate. This keeps permutations of parallel links
and loop ends visible. In either case the quotient records exactly the
permitted correspondence of gates, ports, colours and mates.

**⟨1⟩5. Solve the lifting problem.** Given a quotient correspondence and
target link bits $b'$, the two turn bits at the ends of each link must
sum to $b\oplus b'$.

> **⟨2⟩1.** Summing the equations at gates proves that source and target
> total link parities must agree.
>
> **⟨2⟩2.** Conversely initialise one end of each link to the required
> difference and the other to zero. Choose any spanning tree and visit
> nonroot gates children first. If the gate sum is odd, turn both ports
> of its parent link. This preserves every link equation and fixes that
> gate permanently. The root is then correct by the total parity.
>
> **⟨2⟩3.** In the homogeneous system each link has a single free bit
> shared by both ends. Choose chord bits arbitrarily. Tree bits are
> forced by the same elimination. Hence a basis is obtained by extending
> one unit vector per chord. This argument also allows loops.

**⟨1⟩6.** Order ports canonically by quotient number of the mate gate,
or by explicit quotient port number. Put the unique total twist, if
present, on the link incident to canonical port zero, then group vertices
stably by colour. By ⟨1⟩3–5 this model is independent of all temporary
coordinates. Every quotient automorphism lifts by ⟨1⟩5, and any two
lifts differ by the kernel generated in ⟨2⟩3. Thus lifted generators and
chord vectors suffice. Multiply the quotient order by two per chord.
QED.

**Lean scope.** [`SparseCFI`](../../lean/Canon/SparseCFI.lean) treats the
equations in ⟨1⟩5. Present the spanning tree in leaf-removal order
(`Tree`) and the other links as a list of chords, with repetitions
and loops allowed. The residual at a vertex is the XOR of its current
port turns. `deposit_total` computes the initial sum of residuals from
the twist differences. `run_total` shows that turning both ends of a
link preserves that sum. In `tree_solution` the first vertex removed
forces its parent-link bit, since the remaining links avoid it.
Induction proves that the resulting sweep is the unique solution iff
the residual sum is zero. `lifts_exact` characterises every assignment
by its chord word and this sweep. `lifts_count` proves distinctness
and the exact count, zero or $2^{|\mathrm{chords}|}$. This is a
mathematical enumeration. Rust builds a basis without expanding it.
Recognition, the port coordinates, equivariance of the quotient order
and generation from the unit vectors use the paper arguments above.

## An incidence invariant

**⟨1⟩1. Recognise two sides.** For the optional
[incidence invariant](../../src/sparse/plane.rs) require degree $k$
between 3 and 25, two named colours, $k(k-1)+1$ vertices on each side,
and only cross edges. Call the lower colour points and the other lines.
Reject the reduction if two points have multiple common lines or dually.
Each point sees $k(k-1)$ distinct other points through its lines. Thus
each pair has a unique join and dually a unique meet. The cutoff bounds
the workspace of this optional table.

**⟨1⟩2. Enumerate elations.** For a point $C$ on a line $L$ consider
collineations fixing $L$ pointwise and preserving every line through $C$.
Take two distinct such lines $U,V$ other than $L$, points $A$ on $U$
and $B$ on $V$ different from $C$.

> **⟨2⟩1.** Given $A\mapsto D$, for $X$ off $U$ and $L$ the image must be
> $$CX\ \cap\ D(AX\cap L).$$
> The first line is invariant, the second is the forced image of $AX$.
> They are distinct since $D$ is off $CX$. The image lies off $L$
> since the second line meets $L$ away from $C$.
>
> **⟨2⟩2.** This finds the image of $B$. Use $B$ and its image in the
> same construction for points of $U$. In particular $D=A$ gives only
> the identity. Trying all other $D$ in $U$ except $C$ is exhaustive.
>
> **⟨2⟩3.** Early rejection compares the intersections with $L$ of
> selected joins before and after the map. Every elation must pass.
> Finally check bijectivity and collinearity of the images of every
> line. A point bijection taking each line onto a line gives a line
> bijection since distinct lines are distinct sets of size $k$.
> The given centre and axis conditions hold by construction.

**⟨1⟩3.** Count the passing nonidentity maps at each centre and at each
axis, summing over incident flags. By ⟨1⟩2 this counts an intrinsic set
independently of every choice of probes. Conjugation transports it under
any isomorphism. Use these counts as extra initial marks in the general
search. No generation assumption about elations enters the proof. QED.

**Lean scope.** [`SparsePlane`](../../lean/Canon/SparsePlane.lean) starts
from unique joins and meets and two points on each line. It proves
⟨1⟩2–3 for each incident flag, including the use of arbitrary samples.

> **⟨2⟩1.** `Elation.reconstruct` and `Elation.candidate` recover the
> entire point map from one image. `Elation.sample` proves that comparing
> intersections with the axis cannot discard a genuine map.
>
> **⟨2⟩2.** Even for an untested candidate, `projection` proves that
> both lines used in the intersection are distinct, the resulting point
> lies on the required ray off the axis, and reversing the projection
> recovers the original point. Consequently the two-probe extension
> really sends $A$ to $D$, preserves rays and fixes the axis.
> `passes_iff` proves that the sampled, injective, line-preserving
> candidates are precisely the images at $A$ of nonidentity elations.
>
> **⟨2⟩3.** `Mark.enumeration` replaces a duplicate-free list of passing
> choices by a duplicate-free list of all the nonidentity maps.
> `Iso.mark_invariant` uses conjugation along a colour-preserving
> incidence isomorphism to prove equality of the two list lengths.
> The two sides can use different probes and samples.

The plane recognition counts, implementation of the tables and loops,
and summation of these contributions over flags remain paper arguments.

## Evidence boundary

The Lean results concern mathematical models. The connection to the Rust
algorithms uses the arguments on this page. `Labelling::check_witnesses`
rechecks the image, all generators and the subgroup order by a separate
[stabiliser chain](chain.md). An automorphism subgroup of the stated
order is a lower bound. Completeness and the choice of representative
still use the arguments above. A caller can compare to an independently
known full order. Verification may use more space than production.
