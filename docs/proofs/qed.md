# First-contact generation of QED diagrams

[Guide](../qed.md) · [Graph and sign proofs](qed-graph.md) ·
[General counting proof](qed-counts.md) · [Propagator marks](qed-mark.md)

## Assumptions and claims

Use the [three port tables](qed-graph.md) for a connected nonempty diagram
of a single Dirac species. Let $f$ be the number of labelled sources and
also of labelled sinks, $p$ the number of labelled photons and $L$ the
cycle rank. Each of the $n$ vertices has one entering and one leaving
fermion, and one photon. An isomorphism is any renaming of vertices that
preserves the roles, arrows and external names. A cycle is oriented.
There is no operation of reversing it in the quotient. A 1PI diagram stays
connected on deletion of **any** one internal edge. Use the relative Wick
sign of [the graph proof](qed-graph.md) and factorial-normalised vertices.

**Claims.**

- **G.** [The traversal](../../src/qed/generate.rs) and
  [boundary expansion](../../src/qed/labels.rs) emit each selected
  isomorphism class exactly once unless the caller breaks iteration.
- **B.** The bridge flag computed during growth equals 1PI.
- **M.** [The histogram](../../src/qed/census.rs) gives the sign counts
  of that same stream and exact labelled mass.
- **N.** Under the specified layout, network transports and typed graph
  isomorphisms agree for each vertex permutation.
- **R.** The Lean replay checks the distinctness and the data of the
  emitted classes. An independent orbit count supplies an upper bound
  and hence coverage for the connected reference processes. A second
  traversal can be checked against any requested slice.
- **T.** Two scalar integer recurrences check the unrestricted reference
  counts independently of the general series solver.

Each section names the kernel-checked lemmas and the remaining mathematical
or implementation steps. The Lean files do not compile Rust into Lean.
In particular, the Rust stack and mask representation, the correspondence
of a graph with its oriented block lists, and the counting reductions are
explained below. The checker works directly on vertex tables.

## G. Pointed cores

**⟨1⟩1. Determine the size.** Write $k$ for the number of internal
photons. There are $n-f$ internal fermions and $n=2k+p$ by photon
incidence. Therefore $L=(n-f)+k-n+1=k-f+1$. A negative $k$, or
$n=0$, gives no diagram. There is no vertexless free propagator in G.

**⟨1⟩2. Remove marked vertices.** If $f>0$, retain source zero. Otherwise
keep the vertex of photon zero if $p>0$. With neither kind of boundary,
temporarily point the graph at a vertex. In the exceptional case
$f=1,k=0,p>0$, keep the vertex of photon zero as well.

> **⟨2⟩1.** Delete the other external photons in decreasing label order.
> At each deletion suppress the incident vertex by splicing its fermion
> wires. The marked vertex cannot be a singleton circle or a singleton
> open path with both ends external. Either would be an entire component.
> Our root and the exceptional case leave a nonempty graph. A pure
> photon circle with $k=0$ retains just photon zero.
>
> **⟨2⟩2.** Suppression preserves connectivity, all remaining external
> names, $k$, and the distinction between open and closed fermion lines.
> Each component of the fermion wiring is a directed path of positive
> length in vertices or a directed cycle. This follows by following
> the unique successor and predecessor, stopping only at the two kinds
> of boundary. Temporarily forget the other source and all sink names.
> In vacuum there is no label to forget.

**⟨1⟩3. Construct the discovery order on such a core.** Give an open
path its order from source to sink. Give a circle entered at $v$ its
order starting at $v$ along the arrows. Start with the block of the
root. Repeatedly inspect the least already numbered free photon port.
If its partner is already present, close the chord. Otherwise append
the entire newly reached block. The one pinned external photon, if
present, is never free.

> **⟨2⟩1.** The known vertices are a union of whole blocks. Consequently
> the first entry into an unknown block appends distinct, fresh vertices.
> A chord never changes the list. One can equivalently take the first
> numbered vertex whose mate lies outside the list. All earlier free
> choices are chords or are already paired. This is `contact` in
> [QEDDiscovery](../../lean/Canon/QEDDiscovery.lean), using a self-mate
> for the pinned photon.
>
> **⟨2⟩2.** The list strictly grows on a discovery. If no mate leads out,
> the list is closed under both species and contains the root. Connectedness
> gives all vertices. Thus at most $n$ discoveries suffice. In Lean,
> `Valid` assumes self-membership, distinct elements, the partition laws
> for block lists and closure-connectedness. `order_exact` proves coverage,
> length and absence of repeats for these data.
>
> **⟨2⟩3.** Renaming vertices preserves each choice and sends the list
> to its pointwise image (`contact_rename`, `grow_rename`, `order_rename`).
> The map taking each vertex to its list index is a bijection by ⟨2⟩2.
> It gives construction order, and any numbering giving construction
> order agrees there on every vertex (`numbering_normal`, `unique_numbering`).
> In particular there is no residual choice of a rotation or a permutation
> among equal circles.

**⟨1⟩4. Enumerate without an orbit table.** The search loops over the
root length and then performs ⟨1⟩3 by a stack. On first touching a new
circle choose its length, and on touching a new path choose its length
and the entry offset in $0,\ldots,\ell-1$. Each chord specifies an
existing free port distinct from the head.

> **⟨2⟩1. Soundness.** A new block introduces exactly the designated
> path or cycle and one edge to the known connected part. A chord uses
> two free ports. At a leaf require all vertices, all $f$ open lines,
> and no free ports. Thus both port conditions and connectivity hold.
> Appending blocks in the prescribed order makes this a normal numbering
> by ⟨1⟩3. The arrays for incidence, component numbers and root paths
> outside the current prefix are scratch. Each child overwrites all
> its new entries. Only positions already matched at the parent must
> survive a return.
>
> **⟨2⟩2. Completeness.** Replay a target in the order of ⟨1⟩3. Each
> chord or fresh length and offset is an available alternative. Reserving
> space for still unseen open lines removes no extension. The extra
> prunings are proved in B and ⟨1⟩7 below.
>
> **⟨2⟩3. Uniqueness.** Replay determines even the order of the chords.
> By ⟨1⟩3 the normal core is unique per pointed class. From the first
> vertex of each new block and the matched photon one reads its full
> length, its kind and its entry offset. Two different choice strings
> cannot realise the same normal core.
>
> **⟨2⟩4. Termination.** Every non-root step consumes one of the $k$
> internal photons. The number of alternative lengths, offsets and
> mates at every depth is finite. Enumeration keeps at most $k$ frames.
> A callback break propagates unchanged. An index-space failure is an
> error, never a partial census. As elsewhere, successful allocation
> and completion of the callback are assumed.

**⟨1⟩5. Remove the temporary vacuum point.** The pointed classes of one
unpointed vacuum graph correspond to automorphism orbits on vertices.
Two roots have the same canonical traversal exactly when an automorphism
carries one to the other, by the rooted coding proof in
[QEDGraphCanonical](../../lean/Canon/QEDGraphCanonical.lean). The least
code consequently chooses exactly one orbit. In construction order the
temporary root is vertex zero. The least-old-index tie rule gives
`image[0] == 0` exactly for the selected orbit (`zero_iff`). Retain the
order of the *unpointed* automorphism group from `order_exact`. In all
other cases an external leg fixes a vertex, hence the whole connected
diagram (`boundary_order`).

**⟨1⟩6. Restore external labels.** Put all $(f-1)!$ assignments on the
other sources for $f>0$, and $f!$ on the sinks. For $f=0$ use just the
empty assignment. No two assignments are identified because the rooted
core is rigid by ⟨1⟩3. Permutation generation uses the longest descending
suffix. Exchange the preceding element with the least larger member of
the suffix and reverse the suffix. This is the least greater word since
the old suffix was maximal, the pivot increases minimally, and the new
suffix is increasing. Exhaustion restores the initial increasing word.
The exchange and the reversal of $r$ entries use $1+\lfloor r/2\rfloor$
transpositions. The physical sign uses both label permutations because
inverting the source permutation preserves its parity.

**⟨1⟩7. Reinsert labelled photons in increasing order.** A gap is named
by one of the $f$ sources or the outgoing fermion port of an existing
vertex. On insertion replace $i\to q(i)$ by $i\to *\to q(i)$ and give
the new vertex its photon label.

> **⟨2⟩1.** The [insertion proof](../../lean/Canon/QEDInsertion.lean)
> treats the old wiring as a permutation on vertices plus boundary names,
> using separate input and output copies of a common index type. The
> marked point is `none`. `insertBij` gives a two-sided bijection between
> an old permutation with a gap and a permutation moving the marked
> point. The excluded fixed point was ruled out in ⟨1⟩2. `insertion_iso`
> says that transporting the marked insertion is equivalent to transporting
> the old permutation and chosen gap. Other photon incidences are unchanged.
>
> **⟨2⟩2.** Descending suppression in ⟨1⟩2 is therefore a unique inverse,
> also for successive marked vertices in the same gap. The construction
> never changes the pairing of the external fermions or the number of
> closed loops.
>
> **⟨2⟩3.** A new marked vertex can change the parity of at most one
> circle. With $r$ insertions left, a Furry branch with more than $r$
> odd circles cannot survive. At $r=0$ this is the exact requested test.
> With only photon legs and odd $n$, at least one circle is odd. The
> quenched cut forbids introducing any circle. No loop reversal is used.

**⟨1⟩8. QED for G.** Apply ⟨1⟩2–7 and the bridge proof below. In the
one-vertex cases the only possible placement is the retained photon,
and the unmarked-core construction has no further choices.

## B. Exact bridge masks

**⟨1⟩1. Contract fermion circles for this test only.** An edge of a
circle is never a bridge, including a self-loop or one of two parallel
edges. Contracting each circle preserves connectivity after deleting
any *other* edge because the circle itself stays connected. Every walk
projects to a walk, and every projected walk lifts using paths on these
circles.

**⟨1⟩2. Construct a tree of the contracted graph.** Start with the root
block, then attach each new block with the photon on which it was reached.
Keep all internal fermion arcs of open paths. Each new block is a tree
joined by precisely one edge, so induction gives a spanning tree. The
remaining edges are photon chords. Deleting any chord retains this tree
(`delete_chord` in [QEDCuts](../../lean/Canon/QEDCuts.lean)).

**⟨1⟩3. Assign one bit per tree edge.** In a block with indices
$[s,t)$, give bit $s$ to its discovery photon unless it is the root.
Bit $v$ for $s<v<t$ identifies the arc $v-1\to v$ on an open path.
No two assigned bits coincide. Let $R(x)$ be the set of bits on the
path from the root to vertex $x$.

> **⟨2⟩1.** On arrival from $x$ at entry $u$ the base is $R(x)$ with
> bit $s$ set, or zero at the root. All vertices of a contracted circle
> have this base. On an open path the route to $v$ adds exactly the bits
> $\min(u,v)+1,\ldots,\max(u,v)$. Thus each bit changes on its own
> edge and on no other tree edge. This establishes the `Cut` assumption
> of `bit_exact`.
>
> **⟨2⟩2.** For a chord $xy$, the tree path it bypasses has mask
> $R(x)\mathbin{\mathrm{xor}}R(y)$. The prefix shared by the two root
> paths cancels. Clear these bits from the initially pending tree edges.
> New edges may be marked pending when introduced because all earlier
> routes have zero in those positions (`new_bit`).
>
> **⟨2⟩3.** For each tree edge $e$ the mask bit is covered exactly when
> there is a crossing chord (`bit_covered`). This is equivalent to
> connectivity after deleting $e$ (`deletion_iff`, `bit_exact`). Indeed
> the bit partitions the tree minus $e$. A crossing chord joins its
> two sides. In the converse direction any cut that the other tree
> edges cannot cross must agree with the bit up to exchanging sides,
> since the tree with $e$ was connected.

**⟨1⟩4. Account for the boundary and pruning.**

> **⟨2⟩1.** If the core has more than one vertex, an entire singleton
> block can reach the remainder by at most one photon. This is a bridge
> or the core is disconnected. If the last free photon grows a fresh
> block, the same statement applies across that discovery edge. Thus
> both prunings in 1PI mode are sound.
>
> **⟨2⟩2.** Subdividing an internal arc preserves connectivity after
> deletion of any different edge (`subdivision`). Deleting either half
> is equivalent to deleting the old arc and attaching the new point as
> a leaf to the other end (`leaf`, reversing the undirected pair as
> needed). Extending a source or sink creates a leaf edge whose deletion
> isolates the new point (`isolated`). Later subdivisions cannot fix it.

**⟨1⟩5. QED for B.** The empty pending mask and absence of an external
end insertion are necessary and sufficient by ⟨1⟩1–4. This is independent
of both the canonicaliser's tree test and the replay checker's explicit
edge deletions.

## M. Summation over the boundary

**⟨1⟩1. Choose sufficient statistics.** A row contains the sorted final
or partial circle lengths $\lambda$, 1PI status and automorphism order.
At a given insertion depth the number $v$ of present vertices is fixed.
When an insertion is possible the retained boundary root forces order one
by G. For vacuum the order from G is retained and there is no insertion.

**⟨1⟩2. Count the alternatives from one row.** There are $v+f$ gaps by
G. Each individual circle of length $k$ has $k$ choices that increase
its length by one and preserve 1PI status. Equal lengths are counted
once per circle. The open paths have $v-f-\sum\lambda$ internal gaps
that leave the row unchanged. The $2f$ end gaps set the flag to false
by B. These counts sum to $v+f$. They are independent of the order of
the lengths and of all remaining graph data. Sorting and adding the
resulting counts therefore gives the exact next histogram by induction
using `insertBij`. In 1PI mode drop the end insertions. Apply the Furry
cut to the final lengths. The optional single-cycle selector then
retains a row exactly when its length list has one entry. Thus
`Census::with_closed_loops(1)` and the stream predicate agree, including
the two sign counts and the labelled mass of each retained row (M ⟨1⟩1,
with signs and mass as in ⟨1⟩3–4 below).

**⟨1⟩3. Split signs.** For $f<2$ only the parity of the number of cycles
matters. For $f\ge2$ the factor $(f-1)!f!$ is even. A fixed transposition
of two sinks acts freely and reverses the relative sign, preserving the
row. Pair these assignments and take half the factor for each sign
(`QEDInsertion.exchange`). The labels are still distinct.

**⟨1⟩4. QED for M.** For each sign, a row of $a$ diagrams with group
order $d$ has $a\,n!/d$ distinct vertex-labelled representatives by the
orbit-stabiliser theorem. The denominator for the whole sum is $n!$.
`Census::labelled` accumulates the two integer numerators using `Order`.
Each division is exact by `QEDGraph.order_exact` and Lagrange's theorem.

## N. General network transport

**⟨1⟩1. Map tables to words.** Slot $3v+s$ uses $s=0,1,2$ for the
incoming fermion, outgoing fermion, and photon. Start external names at
$3n$ with consecutive blocks of widths $f,f,p$. The port conditions
give exactly one wire at every slot and each external name exactly once.
Internal wires have distinct ports even at a fermion self-loop. These
are the `Shows` hypotheses of [QEDPorts](../../lean/Canon/QEDPorts.lean).

**⟨1⟩2. Lift a renaming.** Map $3v+s$ to $3\sigma(v)+s$. The inverse
uses $\sigma^{-1}$. These permutations form precisely the group generated
by adjacent triple exchanges, since they compose as the vertex permutations
do and adjacent exchanges generate the symmetric group. They act faithfully
and have positive move sign. This is `Lift`.

**⟨1⟩3. QED for N.** The three roles and fixed labels imply every moved
mate is the mate at the moved position. Conversely the outgoing and
photon slots recover both target tables by injectivity of the respective
encodings. The incoming labels recover the initial vertices by uniqueness
of the external attachments. `network_iff` proves both implications using
the general `Network.Move.step_iff`, assuming ⟨1⟩1–2. In particular take
the two words equal for automorphisms. A physical exchange sign between
different contractions is separate from the vertex-move character.

## R. Replay

**⟨1⟩1. Test one record.** For the decoded process and record, recompute
`canonicalise` on the original input. Reject on invalidity. Compare all
answer fields, boundary dimensions, cycle rank and requested cuts by
[QEDReplay.test_iff](../../lean/Canon/QEDReplay.lean). The table-level
claims follow from `QEDGraph.transport`, `order_exact`, `orbit_exact`,
`negative_eq_contraction`, `onePI_iff` and `classify_canonical`.

**⟨1⟩2. Reject duplicates.** Keep the complete canonical graph as the key.
Check membership before every insertion. Induction on the remaining
records proves that the count increases by one per success, each accepted
key was absent at the start, and the keys are distinct. Conversely
every list of correct pairwise inequivalent records with fresh keys
succeeds (`sound` and `accepts` in
[QEDBatch](../../lean/Canon/QEDBatch.lean)). Use the equivalence criterion
`QEDGraph.complete` to exchange equality of keys and isomorphism of inputs.
`QEDReplay.accepted` specialises this to the actual test.

> **⟨2⟩1. Require one closed cycle.** By `Rule.one_iff`, the cut accepts
> precisely a singleton list $[k]$, with $k$ even when requested. An empty
> list passes the quenched test and fails this one. The list used by
> ⟨1⟩1 is sorted from the decoded graph. Sorting permutes the entries,
> and a permutation of $[k]$ is $[k]$. Thus the graph itself has this
> cycle list. Conversely that list passes with the requested parity.
> This predicate is constant on every final histogram row by M ⟨1⟩1.
> QED by `QEDReplay.accepted_one` and ⟨1⟩2.

**⟨1⟩3. Compare the final number of keys with the caller's
expected count.** If a list of that length covers all admissible keys, an
absent key could be prepended to the distinct accepted keys, producing a
longer distinct sublist of its elements. This contradicts the length
bound (`QEDBatch.covers` uses subset inclusion). Thus a separately justified
bound gives coverage. Without that bound replay proves only the claimed
number of distinct qualifying inputs. Choosing an artificially small
expected count cannot establish exhaustiveness.

For $f=0$, $p>0$, $L>0$ the two single-cycle selectors also check
the [rooted chord bound](qed-chords.md#f-exhaustiveness-in-the-general-graph-replay).
By `QEDReplay.accepted_one_complete` the keys are exactly the requested
classes, including when the parity cut leaves none.

**⟨1⟩4. Supply a bound for unrestricted connected diagrams.** For
$L>0$, [QEDCoverage](../../lean/Canon/QEDCoverage.lean) proves
`exhaustive` using the orbit count of [the series proof](qed-counts.md).

> **⟨2⟩1.** `rank` derives $n+2=2(L+f)+p$ from the tables. The combined
> list of arrivals contains every vertex once, so $n-f$ are internal
> fermion arrivals. A photon is external or joins two vertices, one
> with the smaller name and one with the larger. The mate function
> interchanges the latter two sets. The rank formula follows by counting
> the edges and using positivity to undo truncated natural subtraction.
>
> **⟨2⟩2.** Construct a connected contraction on finite sets.
> Decode a target below $n$ as a vertex and one at least $n$
> as the corresponding leg. The permutation of all fermion arrivals
> supplies a bijection. Each external photon has a unique incident
> vertex, furnishing the reverse incidence needed for the matching.
> A closed cut restricts to a closed cut of the internal edges. Hence
> all vertices have the same colour. Each leg inherits that colour
> from its incident vertex. There is only one possible flavour.
>
> **⟨2⟩3.** Turn equality in the quotient of contractions into an
> isomorphism of the two input graphs. Write the witnessing
> vertex bijection in list order and extend it by fixing all numbers
> at least $n$. Transport of a target then commutes with decoding.
> Apply this to the two sorts of outgoing ports and the sources.
>
> **⟨2⟩4.** For each orbit choose the least code of any graph it
> represents, or a dummy code if none exists. By ⟨2⟩2–3 every
> admissible graph's code occurs in this list. Thus even a one-way
> conversion suffices. Apply ⟨1⟩3 to that list.
>
> **⟨2⟩5.** [QEDReferences](../../lean/Canon/QEDReferences.lean)
> supplies the table witnesses. For each $(f,p)$ the row indexed by
> $n$ is multiplied by $n!$ to check the component recurrence on
> labelled vertices. `QEDCounts.diagrams_exact` proves that each
> accepted entry for a nonempty boundary equals the cardinality of
> the orbit type. For Bhabha at $n=12,14$ these give $1\,162\,266$
> and $21\,499\,754$. For annihilation at $n=10$ they give $63\,540$.
> The separate Furry table gives $399\,922$ at $(n,f,p)=(12,2,0)$.
> The orbit comparisons in ⟨2⟩1–4 use the unrestricted tables only.

**⟨1⟩5. QED for R.** `filtered` applies to any requested 1PI and circle
filters. Every admissible graph is represented in the full traversal
by ⟨1⟩4. Its representative passes the same cuts by `classify_eq`.
Use the retained keys as the covering list in ⟨1⟩3. Thus
`annihilation_proper` requires two successful decoded replays, of
$63\,540$ and $10\,584$ classes, and a count of $10\,584$ retained
entries in the first. [The integration test](../../tests/qed_replay.py)
also compares the actual sorted lists of keys for this slice and the
additional Furry cut.

The [marked replay](qed-mark.md#d-replay-binding-and-limits) checks
a single diagram and edge set supplied separately by the caller.
It makes no stream coverage claim.

The reader streams [text records](../../lean/QEDMain.lean) and applies
the proved `step`. Parsing, command-line flags, the IO loop, compilation,
the external comparison script and the Rust producer are outside these
theorems. A truncated file with too few records fails the count check. With valid equal cardinality,
neither order nor the producer's discovery history is part of the proof.

## T. Integer checks of the reference processes

**Assume** G's rules with no Furry cut. Mark each internal photon by
$z$ and each oriented closed fermion circle by $u$. Do not include an
exchange sign between sinks. Here only, allow a free fermion propagator
in auxiliary series. Everything below is over formal series. Each
coefficient is a polynomial in $u$.

**⟨1⟩1. Count all contractions with $a$ source-sink pairs and no
external photons.** Let $V,A,D$ be these series at $a=0,1,2$ respectively.
At $k$ internal photons the coefficient is

$$
 T_a(k)=\frac{a!}{2^k k!}\prod_{i=0}^{2k-1}(u+a+i).
$$

> **⟨2⟩1.** With no vertices there are $a!$ source-sink pairings.
> The next named vertex enters an existing gap in $a+i$ ways, or
> starts a one-cycle of weight $u$. The last vertex can be removed
> uniquely. This is the unrestricted flow recurrence in
> [the general proof](qed-counts.md).
>
> **⟨2⟩2.** On $2k$ vertices pair the photon ports in
> $(2k)!/(2^k k!)$ ways and divide by $(2k)!$ for the vertex labels.
> The weighted union of components multiplies as ordinary series because
> the choices of vertex subsets cancel the vertex factorials. At integer
> $u\ge0$ the displayed quotient is integral since $(2k)!$ divides a
> product of $2k$ consecutive integers.

**⟨1⟩2. Extract connected boundaries.** Write $C$ for the connected
one-line series including $C_0=1$, and $B$ for connected two-line
graphs. Strip off all vacuum components. For the one-line boundary
$A=VC$. For the two-line boundary either both lines belong to one
connected component, or each belongs to one of two components
distinguished by the source labels, with two choices of sink matching.
Thus $D=V(B+2C^2)$. In particular $VB=D-2AC$. At loop order $L$,
Bhabha scattering requires $[z^{L+1}]B$.

**⟨1⟩3. Isolate a proper one-line block.** Let
$P(z)=\sum_{j\ge1} P_j z^j$ count 1PI graphs on that line with no
external photons. Put $W=zuC$.

> **⟨2⟩1.** A connected component with just one external photon has
> weight $u C$. Remove the vertex carrying its external photon and
> make the two severed fermion half-edges the ends of a line. Removing
> this vertex does not disconnect the graph since the rest of the
> circle connects its neighbours. A singleton becomes the free line.
> Conversely closing the line through this vertex produces one new
> circle. Attaching the component as a pendant photon on an open or
> closed fermion wire costs one further internal photon, giving $W$.
>
> **⟨2⟩2.** Read the open line from the source. It may be free, or
> its first vertex may support such a pendant branch, followed by any
> connected suffix. Otherwise stop at the first fermion bridge or the
> sink. A fermion bridge must lie on the open line because all other
> fermion arcs are on circles. A photon bridge leaves both external
> ends on the same side, by the open line itself. The components it
> separates away are precisely the branches of ⟨2⟩1.
>
> **⟨2⟩3.** In this initial segment strip off the outermost branches
> away from the open line and suppress their attachment vertices.
> Equivalently, take the component of the initial vertex after deleting
> the bridges and replace its pendant attachments by gaps. An attachment
> on the open path cannot be at the start or end of this nontrivial
> segment, since its remaining internal edge there would be a bridge.
> The remaining block is proper. No edge on a cycle becomes a bridge
> by removing a pendant component. Suppressing its degree-two attachment
> preserves properness by B. The two boundary ends and all attachments
> can be recovered uniquely.
>
> **⟨2⟩4.** A block of order $j$ has $2j-1$ internal fermion gaps.
> Each carries an ordered sequence of zero or more pendants, of total
> series $1/(1-W)$. Follow the decorated block by an arbitrary connected
> suffix. This proves the triangular equation
>
> $$
> C = 1+WC+\sum_{j\ge1}P_j z^j\,\frac{C}{(1-W)^{2j-1}} .
> $$

**⟨1⟩4. Compute the two numbers.** At $u=1$ the coefficients of $V$
are $(2k-1)!!$, including $V_0=1$. Those of $A$ and $D$ are
$(2k+1)V_k$ and $(2k+2)(2k+1)V_k$. The unknown coefficient in each
of ⟨1⟩2–3 has multiplier one, and all other unknowns are at smaller
indices. Each proposed coefficient is therefore checked by addition
and multiplication alone.

> **⟨2⟩1.** In [QEDTargets](../../lean/Canon/QEDTargets.lean),
> `check_iff` identifies the finite equations and `unique` proves
> agreement by strong induction on the coefficient index. `dress`
> evaluates $H_m=C/(1-zC)^m$ using $H_m=H_{m-1}+zCH_m$.
> Each recursive call decreases the degree or the exponent, so fuel
> greater than their sum suffices. For $m=2j-1$ and degree $k-j$
> the supplied $k+j+1$ suffices.
>
> **⟨2⟩2.** `electron_fits`, `proper_fits` and `scattering_fits` check
> the equations in the kernel. They give $P_4=189$ and
> $B_6=1\,162\,266$. By G and B the two labelled external photons
> in a proper four-loop graph have $7$ then $8$ choices. Therefore
> $189\cdot7\cdot8=10\,584$ (`targets`).
>
> **⟨2⟩3.** [The integer test](../../tests/qed_series.py) also solves
> ⟨1⟩1–3 at $u=0,\ldots,d$. The $L$-loop polynomial has degree at most
> $L$ because the circles are edge-disjoint independent cycles. Equality
> at those $d+1$ distinct points checks every coefficient up to $L=d$.

**⟨1⟩5. A signed check at large order.** Take $u=-1$. The product in
⟨1⟩1 gives $V=A=1$, hence $C=1$ and $W=-z$. Equation ⟨1⟩3 now gives
$P(z/(1+z)^2)=z/(1+z)$. The substitution has linear coefficient one,
so $P(t)(1-P(t))=t$ and $P(0)=0$. Solving the quadratic with this
constant term gives $(1-\sqrt{1-4t})/2$. By the binomial theorem the
coefficient at $L\ge1$ is $\binom{2L-2}{L-1}/L$. Multiplying by the
two successive internal gap counts gives

$$
 (2L-1)(2L)\frac{1}{L}\binom{2L-2}{L-1}
    = L\binom{2L}{L}.
$$

With one line and two external photons this is even minus odd closed-loop
count in the proper sector. The connected signed difference is zero for
$L\ge1$ by $C=1$ and G. At tree level it is two. The integer test
exercises these identities, which are derived here on paper.

**⟨1⟩6. Check both unsigned totals in quadratic time.** At $u=1$
the vacuum coefficients satisfy $V_k=(2k-1)V_{k-1}$ for $k\ge 1$.
Consequently

$$
 V=1+zV+2z^2V',\qquad A=(V-1)/z,\qquad 1-zC=1/V .
$$

> **⟨2⟩1.** Substitution gives $C=1+zC+zC^2+2z^2 C'$, hence
> $C_k=(2k-1)C_{k-1}+[z^{k-1}]C^2$ for $k\ge1$. There are
> $2k+1$ and then $2k+2$ choices for the two labelled insertions
> in an unrestricted connected diagram. For $k=0$ this gives
> precisely the two orders on the free line.
>
> **⟨2⟩2.** Set $t=z V^2$ and $Y(t)=V(z)-1$. This change of variable
> has a unique formal inverse since $V_0=1$. At $W=zC$, the equation
> in ⟨1⟩3 gives $C(1-zC)(1-P(t))=1$, or $Y(1-P)=t$.
> The vacuum differential equation yields $z\,dt/dz=V(V-1)$.
> The chain rule now gives
>
> $$
> t\,\frac{d}{dt}(Y^2)=Y+Y^2-t .
> $$
>
> **⟨2⟩3.** Start with $Y_0=P_0=0$ and $Y_1=C_0=1$. For $k\ge1$,
>
> $$
> Y_{k+1}=k[t^{k+1}]Y^2,\qquad
> P_k=Y_{k+1}-\sum_{i=1}^{k-1} P_i Y_{k+1-i}.
> $$
>
> Both right sides use known entries. The proper count with two photons
> is $(2k-1)(2k)P_k$. Each step takes $O(k)$ integer operations. The
> sums here and differences in ⟨1⟩5 determine all four parity counts
> uniquely, without residues, extrapolation or general boundary series.

**⟨1⟩7. QED for T.** The kernel checks the integer triangles and
uniqueness in ⟨1⟩4. The reduction from graph classes to these particular
triangles, the fuel argument and the formal series extractions above are
mathematical arguments. There is no Lean theorem identifying the decimal
output of a run of Rust with that coefficient, nor one constructing the
covering list required in R from the integer equations alone.
