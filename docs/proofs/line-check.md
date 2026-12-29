# Certifying phase equations by a forest

A graph of $m$ equations on $n$ coefficients needs only $n$ records of
evidence. Even a component with many inconsistent cycles needs a single
conflict. The caller supplies the graph independently.

[Solver](../../src/lines.rs) ·
[Checker and dimension](../../lean/Canon/LineCheck.lean) ·
[Existence and uniqueness](../../lean/Canon/LineForest.lean) ·
[Group actions](../../lean/Canon/LineAction.lean) ·
[Run the examples](../coefficients.md)

## Data and claim

**H1.** Let $P$ be an abelian group of phases in additive notation.
A phase $p$ acts on values by $T_p$. We assume $T_0=1$,
$T_{p+q}=T_q T_p$, $T_p(0)=0$ and $T_p(v)=T_q(v)$ with $v\ne0$
implies $p=q$. Two examples are a formal zero plus the elements of
$P$ under translation, and a field acted on by a faithful multiplicative
character $\chi$.

**H2.** An edge $e=(u,v,p)$ means $z_v=T_p(z_u)$. The reverse step
uses $-p$. Loops, repeated edges, isolated vertices and the empty graph
are allowed.

**H3.** A certificate records $(r_i,d_i,p_i,w_i)$ at each vertex. Write
$F(e)$ for $p_v=p_u+p$. The checker requires the following properties.

1. $r_i\le i$, $r_{r_i}=r_i$ and every edge joins vertices with the
   same root.
2. At a root $i$, we have $d_i=p_i=0$. Either $w_i$ is empty, marking
   a free root, or it indexes an edge $e$ of this component with $\neg F(e)$.
3. At a nonroot $i$, $w_i$ indexes an incident edge satisfying $F(e)$.
   Its other endpoint $j$ has $d_j+1=d_i$.
4. Every edge in a free component satisfies $F(e)$.

**Claim.** An accepted certificate exists. All accepted certificates
give the same root for each vertex and the same answer, either zero or
a phase times the value of a specified free root. Over a field as in H1,
the dimension is the number of free roots.

## Soundness

**⟨1⟩1.** The executable `check` tests exactly H3. Expand the conjunction
over the $n$ vertices and the conjunction over the input edges. Optional
lookup succeeds precisely for a supplied, in-range edge index. This is
`check_iff`. The proofs below start at the typed, decoded inputs.

**⟨1⟩2.** Each vertex is connected to its stated root. Follow its witness
toward strictly smaller natural depth until a root is reached. All edges
preserve the recorded root. Hence no component can have two roots, and
$r_i\le i$ forces its root to be its least vertex.

**⟨1⟩3.** In any solution, $z_i=T_{p_i}(z_{r_i})$.

* **⟨2⟩1.** At the root this is H1 and H3.2.
* **⟨2⟩2.** Assume it for vertices of smaller depth. For a nonroot, H3.3
  supplies an adjacent parent. Apply the equation forward or backwards.
  The change in potential is the edge phase in the chosen direction.
  Composing phases gives the desired value. This proves `Valid.along`.

**⟨1⟩4.** A conflicting edge kills the entire component. Substitute ⟨1⟩3
at both ends to obtain $T_{p_v}(z_r)=T_{p_u+p}(z_r)$. Since the two
phases differ, H1 forces $z_r=0$. Use ⟨1⟩3 again for every member.
This proves `Valid.killed`.

**⟨1⟩5.** Assign arbitrary values to the free roots, zero to the others,
and extend by ⟨1⟩3. All equations hold by H3.4 on free components and
preservation of zero elsewhere. Reading the roots recovers the assignment.
Every solution has this form by ⟨1⟩3–4. In the field case, the equations
are linear and reading a root is linear. Applying the proved
[coordinate criterion](../../lean/Canon/Quartic/Coordinates.lean) gives
`dimension`. Formal values suffice for `forced`, without assuming the
existence of any embedding of $P$ in a field. ∎

## Construction and canonicity

**⟨1⟩6.** A certificate exists over exact phases.

* **⟨2⟩1.** For each vertex choose its least reachable vertex, and the
  length of a shortest route there. Reachability includes the empty path.
  An edge may be prepended in either direction, so the two endpoints
  choose the same root.
* **⟨2⟩2.** At a nonroot take the first edge of such a shortest route.
  The remaining route is shortest from its new starting point, since a
  shorter one could be prefixed by this edge. Thus depth decreases by one.
  This constructs `Tree` in `tree`.
* **⟨2⟩3.** Accumulate potentials from the roots, assigning phase zero
  there. For each root choose any edge violating $F$ in its component,
  or leave its witness empty if none exists. The reference construction
  picks the first such edge. The checks now follow by construction.
  This proves `Tree.built` and `complete`.

**⟨1⟩7.** All accepted certificates agree. By ⟨1⟩2 the roots coincide.
By ⟨1⟩4–5 the zero verdict is intrinsic. At a live root choose the formal
value tagged by phase zero. The same solution propagated through either
forest must give the same phase at each vertex. The checkers can therefore
compare answers even when the forests themselves differ. This is
`canonical`. Potentials inside a killed component need not agree. ∎

## From group generators to equations

**H4.** A group $H$ acts on the right, with a phase $c(x,g)$ satisfying
$c(x,1)=0$ and $c(x,gh)=c(x,g)+c(xg,h)$. A bijection identifies vertices
with objects. Every listed edge is induced by a permitted arrow, and
every chosen generator is listed at every object. The generators span $H$.

**⟨1⟩8.** Generator equations give all equations. The identity follows
from the unit law. Multiplication follows by composing transports.
Inversion follows by undoing a transport. Induct on the generated subgroup
to prove `Cocycle.of_generators` and `solutions_iff`.

**⟨1⟩9.** An object is forced to zero exactly when it has a stabiliser
element of nonzero phase. One direction is H1. For the other, assign a
unit to the object and propagate to every point of its orbit. Any two
paths to the same point differ by a loop of phase zero, so this is
well-defined. Giving zero to all other orbits completes the solution.
This proves `Cocycle.forced_iff` and `obstruction`.

**⟨1⟩10.** The symbol convention in the [coefficient quotient](lines.md)
identifies the source with a multiple of the target. For the equation
$z_{xg}=\chi(c(x,g))z_x$ take the inverse multiplier
$\chi(-c(x,g))$. Faithfulness turns the stabiliser test of ⟨1⟩9 into
the quotient's vanishing test. By `Line.zero_iff` a weighted symbol
vanishes precisely when its coefficient is zero or its variable was killed.
This proves `Cocycle.symbol`. ∎

## The linear-time implementation

Build the adjacency array by counting endpoints, taking prefix sums and
filling backwards. Start a breadth-first search at each unseen vertex in
increasing order. The first discovery of a vertex records its parent,
depth and phase. A vertex enters the queue once, and each incident edge
is examined once at each end. Testing an edge after both ends are assigned
can record a conflict immediately, since those assignments never change.
The first vertex of each search is the least one in that component.
This implements the construction of ⟨1⟩6 in $O(n+m)$ operations and space.
The checker reads both arrays once. The proof has $n$ records.

Rust stores reduced rational turns with unsigned 64-bit numerators and
denominators. The product denominator and the two cross products fit
in 128 bits. The sum modulo the denominator $d$ can be computed without
overflow by subtracting $d-y$ from $x$ when $x\ge d-y$, and adding $x+y$
otherwise. Reduce before testing the output bound. An unrepresentable
new potential returns an error. On a chord, an unrepresentable reduced sum
cannot equal the stored representable potential, so it witnesses a mismatch.

Lean uses arbitrary-precision rational turns for the checks. The existence
theorem concerns exact phases. It makes no promise that a bounded Rust
producer has sufficient arithmetic range or memory. Parsing, allocation
and the native implementations are tested separately.
