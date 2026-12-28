# Alternating cycles of two coloured matchings

**Module** [Canon.Alternating](../../lean/Canon/Alternating.lean)

**Assume** a finite set $X$ of wires, with two named partners $L,R$ on
$X$ satisfying
$$
L^2=R^2=1,\qquad Lx\ne x,\qquad Rx\ne x
\quad(x\in X).
$$
The two partners of a wire may coincide. A second system on $Y$ uses
$L',R'$. An isomorphism is a bijection $h$ from $X$ to $Y$ satisfying
$hL=L'h$ and $hR=R'h$ (`IsIso`). In particular, the names of the two
colours are fixed.

**Define** $F=R\circ L$. A cycle $c=(a,k)$ records a start $a$ and the
least positive $k$ with $F^k a=a$ (`Cycle`). For $0\le i<k$, write
$e_i=F^i a$ and $o_i=L e_i$. Each column of the tour reads
$$
e_i\xrightarrow{L}o_i\xrightarrow{R}e_{(i+1)\bmod k}.
$$
The list $W(c)$ (`Cycle.wires`) stores all $e_i$ in increasing index order
and then all $o_i$ in increasing index order. For a list $C$ of cycles,
$W(C)$ concatenates their wire lists. A `Decomposition` requires $W(C)$
to enumerate $X$ exactly once. Write $K(C)$ for the list of $k$ values
(`parts`). List permutation preserves multiplicities.

**Prove**

- **A1** Each cycle is a whole connected component with $2k$ distinct
  wires. A wire has coincident partners exactly in a component with $k=1$.
- **A2** Given a finite list covering $X$, `decompose` produces a
  decomposition. For every decomposition, $|X|=2\sum K(C)$ and the system
  is connected exactly when $C$ has length one.
- **A3** For any decompositions $C,D$ of the two systems, the systems
  are isomorphic iff $K(C)$ and $K(D)$ are permutations of one another.
- **A4** Every list $K$ of positive parts with $2\sum K=|X|$ occurs on $X$.
  Sorting the computed parts gives a complete invariant whose range is
  exactly the nondecreasing lists satisfying these conditions.

The executable functions take decidable wire equality and a proof that
the input list covers all wires. Arbitrary order and repeated entries
are allowed. When using the list length as $|X|$, we additionally require
distinct entries. For a purely existential use of `decompose_spec`,
classical decidable equality suffices.

## Proof

**⟨1⟩1. Establish the two rows of the tour.**

> **⟨2⟩1. Cancellation.** Each involution is its own inverse, hence
> injective (`Matchings.L_inj`, `R_inj`). Induction on $j$ gives
> $F^{i+j}a=F^j(F^i a)$ and injectivity of $F^j$ (`walk_add`, `walk_inj`).
> If $F^i a=F^j a$ for $0\le i<j<n$, cancelling $F^i$ gives
> $F^{j-i}a=a$. Thus if no positive exponent below $n$ returns, the first
> $n$ entries are distinct (`prefix_nodup`).
>
> **⟨2⟩2. Reversal.** The equation $FLF=L$ follows by cancelling
> $L^2$ and $R^2$. By induction, $F^i L F^i=L$ (`reverse_walk`).
> For a cycle and $0\le i\le k$, apply this identity to $F^{k-i}a$.
> Since $F^k a=a$, we get $F^i(La)=L F^{k-i}a$ (`Cycle.reverse`).
>
> **⟨2⟩3. No crossing.** Suppose $F^n a=La$. For $n=0$, this fixes
> $a$ under $L$. For $n=1$, it fixes $La$ under $R$. Both contradict
> the assumptions. For $n=j+2$, cancel one $F$ using $FLF=L$ to get
> $F^j(Fa)=L(Fa)$. This contradicts induction on $n$, with the starting
> wire generalised (`walk_ne_left`). Now an equality $F^i a=L F^j a$
> would give $F^{i+j}a=La$ by applying $F^j$ and using ⟨2⟩2.
> Hence the rows are disjoint (`disjoint_rows`).
>
> **⟨2⟩4. Count positions.** Take $n=k$ in ⟨2⟩1. Minimality of $k$
> makes the first row distinct. Applying the injective $L$ makes the
> second row distinct. By ⟨2⟩3 their concatenation has $2k$ distinct
> entries (`Cycle.nodup`, `Cycle.length`, `Cycle.mem_wires`).

**⟨1⟩2. Identify the component and the double edge.** A subset $U$ is
closed if it contains both partners of each member (`Matchings.Closed`).
A wire $y$ is reachable from $x$ if every closed set containing $x$
contains $y$ (`Reachable`). This is the least closed set definition of a
component. Indeed the endpoints of finite walks from $x$ form a closed
set containing $x$, and induction on the walk puts each endpoint in
every such set.

> **⟨2⟩1. Closure of the tour.** $L$ exchanges $e_i,o_i$. By definition
> $R o_i=e_{i+1}$, with $e_k=e_0$ by the return equation. Involutivity
> gives $R e_i=o_{i-1}$, using $o_{k-1}$ at $i=0$. Thus $W(c)$ is closed
> (`Cycle.closed`).
>
> **⟨2⟩2. Connectivity.** For closed $U$, membership of $x$ is equivalent
> to membership of $Lx$, and likewise for $Rx$, by applying closure twice
> (`Closed.left`, `Closed.right`). Induct on the exponent of $F$
> (`Closed.walk`). Every entry of $W(c)$ belongs to $U$ iff $a$ does
> (`Cycle.constant`). Thus from any entry one reaches every other entry.
> By ⟨2⟩1 one cannot reach anything outside $W(c)$ (`Cycle.reachable_iff`).
>
> **⟨2⟩3. Coincident partners.** The predicate $Lx=Rx$ is closed. If
> both partners equal $y$, both partners of $y$ equal $x$. By ⟨2⟩2
> the predicate holds anywhere in the cycle iff it holds at $a$.
> At $a$ it is equivalent to $RLa=a$ by involutivity of $R$, hence
> to $k=1$ by minimality (`Cycle.double_iff`). In this case the two
> distinct wires carry both colours between them.
>
> **⟨2⟩4. QED for A1.** Combine ⟨1⟩1 with ⟨2⟩1–3. Each colour pairs the
> $2k$ wires into $k$ pairs. Contracting each pair to a vertex on its own
> side therefore gives $k$ vertices per side, with parallel wires for $k=1$.

**⟨1⟩3. Find a cycle at any remaining wire** (`firstReturn`, `cycleAt`).
Suppose a list $S$ covers all $F^i a$. The search starts with candidate
$n=1$ and fuel $b=|S|$.

> **⟨2⟩1. Invariant.** Maintain $n>0$, no return at any $0<i<n$, and
> $|S|<n+b$. These hold initially. If $F^n a=a$, the invariant gives
> the required positive first return. On a miss with $b>0$, replace
> $(n,b)$ by $(n+1,b-1)$. The miss supplies the single new inequality.
>
> **⟨2⟩2. Termination.** A miss at $b=0$ would make the first $n+1$
> entries distinct by ⟨1⟩1. They all belong to $S$, so $n+1\le |S|$
> by `List.Nodup.length_le_of_subset`, contradicting ⟨2⟩1. Fuel decreases
> on every recursive call. The result always includes a proof of
> minimality and closure.

**⟨1⟩4. Remove whole components** (`peel`, `decompose_spec`).
For a list $S$ with closed membership and fuel at least $|S|$, prove
that the output wire list is distinct and has exactly the members of
$S$. Induct on the fuel.

> **⟨2⟩1. Base and choice.** The empty list gives no cycles. A nonempty
> $S=a::T$ has positive fuel. By closure and ⟨1⟩2, $S$ covers all
> $F^i a$. Apply ⟨1⟩3. Every wire of the resulting $c$ belongs to $S$
> by `Cycle.constant`, since $a\in S$.
>
> **⟨2⟩2. Residual set.** Filter $T$ to keep precisely the wires outside
> $W(c)$. Since $a\in W(c)$, the result has membership $S\setminus W(c)$
> even when $a$ occurs repeatedly. A partner of a remaining wire stays
> in $S$. If it lay in $W(c)$, its partner would lie there too by
> ⟨1⟩2 and involutivity, a contradiction. The residual set is closed.
>
> **⟨2⟩3. Inductive step.** The filtered list has length at most
> $|T|=|S|-1$, so one less unit of fuel suffices. Apply induction.
> Prepending $c$ gives distinct wires by A1 and the disjointness in
> ⟨2⟩2. The two sets of wires together give exactly the members of $S$.
>
> **⟨2⟩4. Full coverage.** The initial cover of $X$ is closed. Use its
> length as fuel. The invariant gives both fields of `Decomposition`.

**⟨1⟩5. QED for A2.** All parts are positive by the definition of
`Cycle` (`parts_positive`). Summing the lengths in A1 gives
$|W(C)|=2\sum K(C)$ (`wires_length`). A distinct cover and $W(C)$
are permutations, proving `Decomposition.size`. For connectivity
(`Decomposition.connected_iff`), a single cycle suffices by ⟨1⟩2.
Conversely a wire reaching every wire must lie in every cycle, since
each cycle has closed complement by ⟨1⟩4 step ⟨2⟩2. Two cycles would
contradict disjointness. Zero cycles would leave no starting wire.

**⟨1⟩6. An isomorphism preserves all parts, with multiplicity**
(`IsIso.parts_perm`). Let $h$ be an isomorphism.

> **⟨2⟩1. Image of a component** (`IsIso.component`).
> Suppose $h(a)$ lies in $W(d)$ for $c=(a,k)$. The preimage of $W(d)$
> is closed since $h$ commutes with both colours. It contains $a$, hence
> $W(c)$ by ⟨1⟩2. In the other direction the image of $W(c)$ is closed
> and contains $h(a)$, hence $W(d)$ by the same step. Thus the image
> list of $W(c)$ and $W(d)$ have equal membership. Both are distinct
> by injectivity and A1, so they are permutations. Their lengths agree
> and A1 gives equal half-lengths.
>
> **⟨2⟩2. Match one occurrence at a time** (`match_images`).
> Induct on $C$, assuming the image list of $W(C)$ is a permutation
> of $W(D)$. This holds initially by bijectivity and the decomposition
> hypotheses. If $C$ is empty then $D$ must be empty, since each cycle
> contains its start. Otherwise take the first cycle $c$ of $C$. Its
> start maps into a cycle $d$ of $D$. Move that occurrence to the front
> (`move_front`), which only permutes the concatenation. By ⟨2⟩1 we can
> replace the image block of $c$ by $W(d)$, then cancel this common
> prefix (`List.perm_append_left_iff`). Induction applies to the tails.
> Restore the equal half-lengths and undo the reordering. This proves
> the required permutation of parts even when several parts coincide.

**⟨1⟩7. Construct an isomorphism from a permutation of parts**
(`iso_of_parts_perm`). Assume $K(C)$ and $K(D)$ are permutations.
Work on pairs $(x,y)$ with both colours acting coordinatewise
(`product`). These are again fixed-point-free involutions, by the
involution laws in each coordinate and fixed-point freedom in the first.

> **⟨2⟩1. Pair two cycles of equal half-length** (`pair_cycles`).
> Start at their two starts together. The projections preserve both
> colours, hence commute with the two-step walk by induction
> (`Preserves.walk`). Both projections return at $k$, and the first
> excludes any earlier positive return. This gives a product cycle.
> Its wire list projects in order onto each original wire list, by
> applying the projections to the two rows (`map_wires`). The list
> is closed under the product colours by ⟨1⟩2.
>
> **⟨2⟩2. Align all cycles** (`align`). Induct on $C$. If it is empty,
> the permutation forces $D$ empty. Otherwise move a matching occurrence
> of its first part to the front of $D$ and cancel the two equal parts.
> Concatenate the paired list of ⟨2⟩1 with the list supplied by induction
> for the tails. The union is closed since each list is closed. Its first
> projection is $W(C)$ and its second projection permutes $W(D)$.
>
> **⟨2⟩3. Read the graph** (`projection_inj`, `graph_bijection`).
> In a list of pairs whose projections each enumerate their respective
> type exactly once, equal first coordinates imply equal positions and
> hence equal pairs. The same holds for second coordinates. Thus for
> each $x$ there is exactly one $y$ paired with it. Taking $h(x)=y$
> gives a total function. Uniqueness for the second coordinate gives
> injectivity and its coverage gives surjectivity.
>
> **⟨2⟩4. Preserve both colours.** Apply ⟨2⟩3 to ⟨2⟩2. Closure of
> the graph sends $(x,h(x))$ to $(Lx,L'h(x))$ and $(Rx,R'h(x))$.
> Uniqueness forces $h(Lx)=L'h(x)$ and $h(Rx)=R'h(x)$.

**⟨1⟩8. QED for A3** (`isomorphic_iff`). Combine ⟨1⟩6 and ⟨1⟩7.
In particular, the identity isomorphism compares any two choices of
decomposition for one system.

**⟨1⟩9. Construct and identify the standard cycle** (`ring`).
For $k>0$ take $\{0,\ldots,k-1\}\times\{0,1\}$. The second coordinate
is the row, represented by a Boolean. Indices below are cyclic.
Define $L$ to exchange $(i,0)$ and $(i,1)$, and $R$ to exchange $(i,1)$
and $(i+1,0)$.

> **⟨2⟩1. Matching laws.** Both maps flip the row and therefore have
> no fixed points. Two flips restore the row. For $R$, the changes of
> index cancel since cyclic successor and predecessor are inverse,
> including the wrap between $0$ and $k-1$ (`next_prev`, `prev_next`).
> In modular coordinates successor is addition of one by the last-index
> case split. Subtracting one then adding one restores the index, so
> predecessor is subtraction of one (`next_eq`, `prev_eq`). These give
> the partner formulas `ring_left` and `ring_right`, also when $k=1$.
>
> **⟨2⟩2. First return and coverage.** Starting at $(0,0)$, induction
> gives $F^i(0,0)=(i,0)$ for $i<k$ (`ring_walk`). The next step from
> $(k-1,0)$ returns to $(0,0)$, giving first return $k$ (`ringCycle`).
> The two rows contain every wire, and A1 gives distinctness. This is
> a one-cycle decomposition (`ring_decomposition`).
>
> **⟨2⟩3. Coordinates for an arbitrary cycle.** Send $(i,0)$ to $e_i$
> and $(i,1)$ to $o_i$ (`Cycle.wire`). The equations of ⟨1⟩2,
> including the wrap at $k$, show that this map preserves both colours
> (`Cycle.alternating`). It takes the standard wire list in order to
> $W(c)$ (`Cycle.map_ring`). Since the standard list covers its domain
> by ⟨2⟩2 and $W(c)$ is distinct by A1, this gives an injection with
> image exactly $W(c)$ (`Cycle.wire_injective`, `Cycle.wire_image`).

**⟨1⟩10. Realise any admissible list** (`realise_iff`).
Necessity of positivity and size follows from A2. Assume now that
$K$ is a list of positive parts and $|X|=2\sum K$.

> **⟨2⟩1. Embedding.** An injective map preserving both colours carries
> a cycle to one with the same half-length. Commutation with $F^i$
> carries the return equation forward and injectivity reflects any
> earlier return (`embed`). Applying this to a list maps all its wires
> in order and leaves its parts unchanged (`embed_wires`, `embed_parts`).
>
> **⟨2⟩2. Disjoint union.** Take the empty system for the empty list.
> For $k::K'$, combine the standard cycle of ⟨1⟩9 with the system for
> $K'$ supplied by induction. Use the disjoint sum of their wire types
> and act separately on each summand. The two inclusions satisfy ⟨2⟩1.
> Their wire lists cover the sum exactly once since their images are
> disjoint. Concatenation gives the desired order of parts
> (`disjoint_union`, `model`).
>
> **⟨2⟩3. Transfer to $X$.** By A2 the resulting wire list has length
> $|X|$. Zip it with the given distinct enumeration of $X$. Equal lengths
> ensure that both projections are complete. Apply ⟨1⟩7 step ⟨2⟩3 to
> obtain a bijection $h$. On $X$ take the partners $hLh^{-1}$ and
> $hRh^{-1}$. These square to the identity, and any fixed point would
> pull back to one in the original system (`relabel`). Now ⟨2⟩1
> transports the cycles. Bijectivity gives distinctness and coverage,
> and the parts remain $K$.

**⟨1⟩11. QED for A4.** The function `profile` sorts the computed
half-lengths in nondecreasing order.

> **⟨2⟩1. Sorting.** The natural order is transitive and total.
> By `List.pairwise_mergeSort` and `List.mergeSort_perm`, the result is
> sorted and permutes the computed parts. By ⟨1⟩8 applied to the
> identity, it permutes the parts of any decomposition
> (`profile_sorted`, `Decomposition.profile_perm`).
>
> **⟨2⟩2. Equality test.** Sorted lists of natural numbers which are
> permutations are equal by antisymmetry (`List.Perm.eq_of_pairwise`).
> Thus ⟨2⟩1 and A3 give equality of profiles iff the two systems are
> isomorphic (`profile_eq_iff`). Sorting preserves length, so A2 tests
> connectivity by profile length one (`connected_iff_profile_length`).
>
> **⟨2⟩3. Range.** By ⟨2⟩1 and A2 the profile is sorted, positive in
> every entry and has the prescribed total. Conversely realise a list
> with these properties by ⟨1⟩10. Its profile is a sorted permutation
> of that sorted list, hence equals it by ⟨2⟩2 (`profile_range`).
> This includes the empty list on the empty wire set.

## Regression and scope

The kernel examples use four wires $(a,b)$ with Boolean coordinates.
Fix $L(a,b)=(a,\neg b)$. Taking $R=L$ gives two double edges and
profile $[1,1]$. Changing only $R$ to $(\neg a,b)$ gives one cycle,
with tour $00,01,11,10,00$ and profile $[2]$. The examples compute the
parts and use `profile_eq_iff` to prove that these systems are inequivalent.

The Lean proofs cover A1–A4. The decomposition and profile are executable.
The isomorphism and realisation theorems assert existence, with choice
used to read functions from total graphs. The inputs are typed matchings
with their laws and a proved finite cover. Relating a particular wiring
action to these matchings, computing signs and automorphism orders, and
enumerating integer partitions are separate tasks.
