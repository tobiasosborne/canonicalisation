# UV forests on a directed QED circle

A subtraction acts on an **embedded interval**. Erasing photon labels or
recording just which chords cross loses information even before evaluating
a numerator. Here we retain the interval until it has been replaced by its
local operator. This gives a direct count and a way to skip the expansion
of entire families of subtraction terms.

Run [check.sh](check.sh) with Bash from any directory. It uses Python 3
and the repository's pinned Lean 4 toolchain with Std only. No library build
or network input is needed with that toolchain installed. The code is an
independent research calculation. There is no master integral evaluation.

## 1. Which embeddings can occur?

**Assume** one directed trivalent electron circle, $N$ even and at least
four fixed labelled background photons, and $k$ internal photon pairs.
A subgraph is a nonempty selection of internal **edges** with incident
vertices. We require connectedness, positive loop number, no bridges,
and superficial UV degree at least zero at $d=4$. A proper subgraph
excludes the whole graph. A forest is a set of such subgraphs, pairwise
vertex-disjoint or nested by edge inclusion. See
[Zimmermann (1969)](https://doi.org/10.1007/BF01645676) and
[Herzog, §3](https://arxiv.org/pdf/1711.06121#page=5) for the forest
formula and the order of subtraction. Here we classify proper forests,
including the empty one. Overall renormalisation is a separate question.

**Claim F.** For any $k$ all proper UV subgraphs are intervals satisfying
the test below. For $k=2$ the table and compatibility rule exhaust the
forests with their embeddings. [Coverage.lean](Coverage.lean) checks the
degree implication, the cut argument on a line and the template analysis.

**⟨1⟩1. Fix representatives.** Rotate to external photon 0, read forward
and name pairs by first occurrence. Relabellings carry vertices, edges,
marks and ports forward together. Equality of the resulting words with
the same directed starts and widths of marks is exactly isomorphism by
such a map, by matching successive positions. A fixer fixes the root and
hence every vertex. There is no reflection quotient. Choosing the $2k$
positions, pairing them and permuting the other $N-1$ labels gives

$$
W_k(N)=\frac{(N+2k-1)!}{2^k k!}.
$$

Every diagram has automorphism order one, one fermion-loop minus sign
and loop rank $k+1$. The spanning circle remains connected on deleting
any one edge. All open electron subgraphs below have an ordered input
and output, with no additional fermion-loop sign.

**⟨1⟩2. Cut to a line.** The QED power count is
$\omega=4L-I_e-2I_\gamma=4-3E_e/2-E_\gamma$ by trivalence and Euler's
formula. A proper subgraph with the full circle omits at least one photon
pair, so $E_\gamma\ge N+2$. Otherwise, the electron edges form $p$ paths
including isolated vertices, with $E_e=2p$. Thus $p=1$ and
$E_\gamma\le1$ by §1 ⟨1⟩1 and §1's degree bound (`one_path`).
An omitted chord with both ends on this path would give two free ports.
Consequently every internal pair is selected. With $h$ such pairs, the
width in vertices is $2h$ (self-energy $S_h$) or $2h+1$ (vertex $V_h$).
The free port can be the endpoint of a chord going outside the interval.

**⟨1⟩3. Test every cut** (`no_bridge_iff`). A chord can be removed while
the path remains. Removing a path edge leaves two pieces. They reconnect
exactly when a chord crosses the cut. For a missed cut the indicators of
the two sides give a separating colouring. Conversely an edge crossing
the cut forces equal colours on the two paths. This proves necessity and
sufficiency. In particular both extreme vertices are paired internally.
The scan in [forests.py](forests.py) can stop after an exactly closed
prefix or two fixed labels. Any extension would fail the cut or port test.

**⟨1⟩4. List the templates for $k=2$.**

> **⟨2⟩1.** With one chord the only possibilities are `aa` and `axa`
> (`single_template`). With two, order the left endpoints. The first
> must start at the first vertex, the second must start before the first
> chord closes, and the last endpoint must close a chord. These conditions
> suffice by ⟨1⟩3 (`two_cuts`). The orders are `abba` and `abab`, with
> zero or one free photon `x` in an interior gap (`pair_template`).
>
> **⟨2⟩2.** A child is exactly a chord of span one or two steps, by
> ⟨2⟩1. The table gives inclusive zero-based offsets in the parent
> (`child_iff`, `nested_table`). Two entries are alternatives.

| Parent | Word | Possible one-loop children |
|---|---|---|
| $S_2$ | `abba` | $S_1[1,2]$ |
| $S_2$ | `abab` | $V_1[0,2]$ or $V_1[1,3]$ |
| $V_2$ | `axbba` | $S_1[2,3]$ |
| $V_2$ | `abxba` | $V_1[1,3]$ |
| $V_2$ | `abbxa` | $S_1[1,2]$ |
| $V_2$ | `axbab` | $V_1[2,4]$ |
| $V_2$ | `abxab` | none |
| $V_2$ | `abaxb` | $V_1[0,2]$ |

**⟨1⟩5. Resolve conflicts.** For a given chord only one arc can be
a one-loop mark since the complement has at least $N-1$ fixed photons.
Two intersecting distinct one-loop marks must use both chords. Cut the
circle outside their union. Their distinct endpoints and span at most
two force four consecutive alternating ends (`overlap`). The middle
electron edge is shared. Thus even edge-disjointness would give the
same rule. The union is exactly the second row in the table. A two-loop
parent contains both chords and leaves at least three labels outside.
Its endpoints are forced by the sole long gap between chord ends
(all other gaps together have at most one label). Any one-loop mark in
that graph must lie inside it. Consequently a forest has at most two
members. The possibilities are empty, singleton, two disjoint one-loop
marks, or a parent with one child. This proves F. **QED.**

## 2. Count by contraction

**Claim C.** For $0\le r\le k$ and each fixed rooted core with $k-r$
chords and $m=N+2(k-r)$ sites, the polynomial enumerating $r$ disjoint
one-loop marks is

$$
[t^r]\left(\frac{1+vt}{1-st}\right)^m
=\sum_{j=0}^{\min(m,r)}
 {m\choose j}{m+r-j-1\choose r-j}s^{r-j}v^j.
$$

**⟨1⟩1. Contract.** Erase each selected pair of endpoints, retaining
the centre in a vertex mark. A centre can be photon 0 or an endpoint
of any unselected chord. Read the core from 0. Record at each site a bit
for a vertex wrapping that site, and the number of self-energy blocks
in the gap **after** it, including the last gap leading to the root.

**⟨1⟩2. Invert.** Wrap each flagged token with a fresh pair. Append the
specified number of adjacent fresh pairs after that block. Rotate back
to photon 0 and rename pairs. The retained tokens in ⟨1⟩1 distinguish
the sites, the unretained tokens are partitioned by the given marks,
and the order of the pairs in a gap is fixed by the direction. Hence
these maps are inverse. Additional unmarked UV subgraphs do not change
this correspondence. It counts marked occurrences, not maximal forests.

**⟨1⟩3. Count.** Each slot in ⟨1⟩2 contributes one optional vertex and
a sequence of selves. Choose $j$ flagged sites and distribute $r-j$
identical selves into $m$ ordered gaps by weak composition. This gives C
with no extra factorial by §1 ⟨1⟩1.

**⟨1⟩4. Specialise.** Let $U=N!$ and $H=(N+2)W_1(N)$. For a parent
choose one of $N$ gaps or sites of one of $(N-1)!$ bare cores and a
row of the appropriate kind in §1. Each row occurs $U$ times. Counting
its children separately and applying ⟨1⟩3 gives the complete census.

| Forest at $k=2$ | All $N$ | $N=4$ | $N=6$ |
|---|---:|---:|---:|
| empty | $W_2(N)$ | 630 | 45,360 |
| $S_1$, $V_1$ each | $H$ | 360 | 20,160 |
| disjoint $SS$ | $(N+1)U/2$ | 60 | 2,520 |
| disjoint $SV$ | $NU$ | 96 | 4,320 |
| disjoint $VV$ | $(N-1)U/2$ | 36 | 1,800 |
| $S_2$, $V_2$ | $2U,6U$ | 48, 144 | 1,440, 4,320 |
| $S_2$ over $S_1,V_1$ | $U,2U$ | 24, 48 | 720, 1,440 |
| $V_2$ over $S_1,V_1$ | $2U,3U$ | 48, 72 | 1,440, 2,160 |
| excluded overlap pairs | $U$ | 24 | 720 |

The last row counts conflicts only. In each such graph the two children
give two singleton forests and two different nested forests, along with
the empty forest and the parent alone. **QED.**

[oracle.py](oracle.py) independently chooses pair positions and checks
every nonempty proper edge subset for $N=4,\ k=0,1,2$, using loop rank,
line powers and connectivity after each deletion, including parallel
edges. It compares sets of **sets of edge masks**. A separate inverse
attachment check covers the parent table at $N=4,6$. It checks both
disjoint insertion inverses for $N=4,\ k=2,3$ and the counts per core.
These finite tests are distinct from the proofs. A failed assertion or
interrupted enumeration is no certificate of completion.
