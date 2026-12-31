# UV forests on a directed QED circle

A subtraction acts on an **embedded interval**. Erasing photon labels or
recording just which chords cross loses information even before evaluating
a numerator. Here we retain the interval until it has been replaced by its
local operator. This gives a direct count and a way to skip the expansion
of entire families of subtraction terms.

**Result.** At four fixed photons and three loops the directed sector has
630 bare diagrams and 1,296 nonempty proper forests. Under the physical
hypotheses in §4 the latter reduce to **72 lower-loop derivative requests**.
A nested subtraction cancels a wavefunction–mass product that survives in
the disjoint sum. The two-loop on-shell mass constant is an input.

| Question | Derivation | Lean |
|---|---|---|
| Which forests, with which multiplicities? | §§1–2 | [Coverage](Coverage.lean), [Slots](Slots.lean) |
| What cancels before evaluating the core? | §§3–5 | [Slots](Slots.lean), [Ward](Ward.lean), [Mass](Mass.lean) |
| When can a marked representative be reused? | §6 | [Transport](Transport.lean) |
| What extends to all orders? | §§7–9 | [Contraction](Contraction.lean), [Ward](Ward.lean) |

Run [check.sh](check.sh) with Bash from any directory. It uses Python 3
and the repository's pinned Lean 4 toolchain. Each proof imports only
Std or another proof here. [Audit.lean](Audit.lean) checks all six modules
for new axioms or dependencies beyond Lean's standard propositional
extensionality, choice and quotient soundness. No library build or network
input is needed with the toolchain installed.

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
$E_\gamma\le1$ by the degree bound (`one_path`).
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

## 3. Cancellation before enumeration

**Assume** site $i$ has an original factor $B_i$, a relative self-energy
factor $s_i$ in the following gap and a relative vertex factor $v_i$.
The ordered product at that site is $B_i s_i^g v_i^b$ for $g$ selves
and bit $b$. This convention requires a vertex correction that can be
placed on the right, as holds for a scalar multiple of the original
vertex. Different sites can have different noncommuting factors.
The claim applies after local replacement and any required transport.

**Claim T.** In an associative unital ring, the degree-$d$ slot coefficient is

$$
T_i(0)=B_i,\qquad
T_i(d+1)=B_i s_i^d(s_i+v_i).
$$

For fixed total order $r$, the full disjoint sum is the coefficient of
the **ordered** product of these series. If $s_i+v_i=0$ at every site,
every positive-order coefficient is zero.

**⟨1⟩1. Pin down the finite sum.** In [Slots.lean](Slots.lean) cut just
before the root block, even if the root is wrapped. A tile is a bare token,
a wrapped token (including the surviving incidence), or one marked self.
A backwards scan remembers the initial run of selves and assigns it to
the preceding token. Induction on the tiles and on the slots proves
`expand_contract` and `contract_expand`. A correctly cut string starts with
a retained block and thus has initial run zero. Each mark adds exactly two
positions (`width_expand`). The correspondence between circular edge masks
and this cut alphabet is §2 ⟨1⟩1–2 and is tested in Python.

> **⟨2⟩1.** At local degree zero there is one option. At degree $d+1$
> choose $(b,g)=(0,d+1)$ or $(1,d)$ (`option_iff`).
>
> **⟨2⟩2.** Choose the first degree from $0,\ldots,r$ and recurse on
> the remainder. The head determines its unique degree and option,
> so induction gives coverage with no duplicates (`arrange_iff`,
> `arrange_nodup`). This is the enumeration behind Claim C.

**⟨1⟩2. Pair signs.** Toggle the first occupied slot between the two
options in ⟨2⟩1. The occupied positions and degrees are unchanged, so
this is an involution preserving the core and $r$ (`flip_invariant`).
Its fixed points have $r=0$ (`flip_fixed_iff`). The number of selves
changes by one, reversing $(-1)^{\#S}$ (`flip_sign`). This sign belongs
to the relative **wavefunction** insertions. The loop sign is common.

**⟨1⟩3. Transfer weights.** Sum the two ordered products in ⟨2⟩1 with
the same tail and distribute (`local_transfer`). Summing the tail at
each remaining degree yields precisely Cauchy multiplication by induction
(`transfer`). If $s_i+v_i=0$, a positive local degree has zero coefficient,
and a positive total degree requires some positive local degree
(`wave_cancels`). This proves T without matrix commutation. **QED.**

A mixed self-energy gives $s_i+v_i=M_i$ instead. In particular at
degree two the slot contributes $B_i s_i M_i$. Dropping its wavefunction
part prematurely changes the mass shift.

## 4. Why the nested counterterms obey the same Ward identity

**Conventions and hypotheses.** Use $d=4-2\epsilon$ for internal lines,
four-dimensional external polarisations, $\mathrm{tr}\,1=4$ and no
chiral vertex. Strip the common factors of $i$ and of the charge so that
the inverse is $D(p)=\not p-m$, $P=D^{-1}$ and the full inverse starts
as $D-\Sigma$. A two-point insertion $L$ thus contributes $PLP$.
An inserted photon contracted with $q$ is $G=D(p+q)-D(p)$. Use the
physical electron mass, Thomson charge and fixed $eF$. Write

$$
a=\alpha/\pi,\quad Z_2=1+a w+a^2 u,\qquad
m_0=m+a\delta+a^2\tau,\qquad
\delta=m z_1,\quad \tau=m z_2
$$

through order two. All constants are central Laurent coefficients.
Only their sector with no further closed fermion loop is used. We need
the following physical inputs.

1. The regulated propagators are two-sided inverses. The regulator and
   subtraction prescription allow the same momentum routing through a
   Ward sum, cyclic traces, linear projection, and the indicated mass
   derivatives before removing the regulator. Infrared singularities in
   on-shell wavefunction and vertex constants must be treated consistently
   on both sides, including any finite restoration terms. No step
   identifies an IR pole with a UV pole or drops a positive power of
   $\epsilon$ before multiplication.
2. Use local QED counterterms. For the on-shell projection take the
   constant and slope of the self-energy in the pole channel, including
   the momentum dependence of its form factors. Use the zero-transfer
   Ward–Takahashi limit with the **same** on-shell projection for the
   Dirac vertex. This includes the Thomson normalisation. The local
   vertex is proportional to the original Dirac matrix, including at a
   photon port that will be sewn into an internal chord. No transverse
   nonlocal form factor is replaced by a constant.
3. The prepared counterterms are obtained recursively by the forest
   rule, with an inner subtraction applied before the outer projector.
   Use $\psi_0=Z_2^{1/2}\psi$ and the inverse quadratic term
   $Z_2(\not p-m_0)$. Ward charge renormalisation makes the background
   product $eF$ invariant up to the conventional scale factors. An
   internal photon-field or charge correction contains another fermion
   loop and leaves the sector linear in $N_f$. Vacuum and Maxwell terms
   are excluded. At $N=4$ assume locality and transversality of the
   **summed** background amplitude to remove any overall degree-zero
   polynomial. A constant tensor transverse to arbitrary external
   momenta vanishes. No individual four-photon graph needs to satisfy
   this. For $N>4$ the whole graph already has negative degree.

For the counterterm Lagrangian see
[Hönemann, Tempest and Weinzierl, Eq. (6)](https://arxiv.org/pdf/1811.09308#page=5).
For the pole and residue conditions see
[Duhr et al., §4.4](https://arxiv.org/pdf/2408.05154#page=22).
The compatibility of the Ward identities with graph renormalisation and
$Z_1=Z_2$ is established in a Hopf-algebra formulation by
[van Suijlekom, §§4–5](https://arxiv.org/pdf/hep-th/0602126#page=8).
We check the actual insertions needed here. These references do not
supply Lean proofs of the analytic hypotheses.

**Claim W.** The two bare self-energy parents generate all six bare
vertex parents under Ward insertion. Their three inner subtraction
terms generate all five nested vertex terms, once each. On the above
hypotheses the local wavefunction and vertex coefficients therefore
agree through order two. [Ward.lean](Ward.lean) checks the finite
differences and the projection algebra.

**⟨1⟩1. Telescope the bare terms.** Put $E=D(p+q)$ and $Q=E^{-1}$.
Then $P-Q=QGP$ by multiplication (`ward_line`). On a line with three
propagators and two intervening photon matrices, subtract its shifted
copy by changing the propagators one at a time. This gives three terms,
with shifted factors to the left of the insertion (`ward_three`).
Neutral photon lines are unchanged. Apply this to both self-energy
parents in §1. The insertion positions are exactly the three internal
gaps of each. At one loop the same argument has just one gap.

**⟨1⟩2. Fix the one-loop sign.** Write $\sigma$ and $b$ for the pole
value and slope of the one-loop self-energy. The contracted vertex is
the unshifted self-energy minus the shifted one by ⟨1⟩1, so its projected
limit is $-b$ by input 2. Pole, unit residue and Thomson normalisation
give $\sigma+\delta=0$, $b-w=0$, $-b+v=0$. Hence $v=w$ (`on_shell`).
The local self insertion is $L=\delta-wD$ and its shifted copy is
$M=\delta-wE$. In particular $L-M=wG$ (`ward_local`).

**⟨1⟩3. Telescope the prepared terms.** Suppress the common outer
photon matrices and integration. In the order of §1 the nested
self-energy contributions are

$$
H(P,L)=PLP+wP+Pw.
$$

The first is `abba` with its two-point child. The other two are the
incompatible alternatives of `abab`. Using ⟨1⟩1–2 gives (`ward_five`)

$$
H(P,L)-H(Q,M)
= (QGP)LP + Q(wG)P + QM(QGP) + w(QGP) + (QGP)w .
$$

> **⟨2⟩1.** The first three terms correspond to `axbba`, `abxba`,
> `abbxa`. In particular the middle term inserts into the **local
> two-point operator**. The resulting inner mark is a vertex.
>
> **⟨2⟩2.** The last two correspond to `abaxb` and `axbab`.
> Inserting in the middle gap of `abab` gives `abxab`, which has
> no child. There is no term containing both overlapping marks.

**⟨1⟩4. Project after preparing.** Add ⟨1⟩1 and ⟨1⟩3. By inputs 1–3
the same pole-channel argument as ⟨1⟩2 gives $v_2=u$ on the aggregate.
The constant insertion is $\tau+w\delta$ by expanding
$Z_2(\not p-m_0)$, so the two-loop self insertion is
$L_2=\tau+w\delta-uD$. These are sums over prepared **roots**. Adding
the nested forests once more would double count.

**⟨1⟩5. Check the pole separately.** By ⟨1⟩2 and $DP=1$,
$H(P,L)=wP+P\delta P$ (`reduce_children`). Denote the projected bare
one- and two-loop self-energies by $\sigma_1,\sigma_2$ and let $\sigma_m$
be the internal mass derivative of the first **at fixed external momentum
before the on-shell restriction**. By input 1 the prepared value is
$\sigma_2+w\sigma_1+\delta\sigma_m$. Its pole equation and that at
one loop give (`second_pole`)

$$
\sigma_1+\delta=0,\qquad
\sigma_2+w\sigma_1+\delta\sigma_m+\tau+w\delta=0
\quad\Longrightarrow\quad
\tau=-\sigma_2-\delta\sigma_m.
$$

Thus $\tau$ is the second coefficient of the bare mass itself. The mixed
term is essential in the local insertion even though it drops out of
the pole equation. This proves W. **QED.**

## 5. Replace the forests by mass derivatives

**Claim M.** Let $A_L(m)$ be the sum of bare $L$-loop background terms
with the factor $a^{L-1}$ stripped, retaining all other mass dependence.
Keep the scales, the couplings and $eF$ fixed. Under §4's hypotheses
the successive coefficients of $1,a,a^2$ after proper forest subtraction
are

$$
A_1,\quad A_2+\delta\,\partial_m A_1,\quad
\boxed{A_3+\delta\,\partial_m A_2+\tau\,\partial_m A_1
             +\tfrac12\delta^2\,\partial_m^2 A_1}.
$$

Here $\delta,\tau$ are evaluated at the reference mass. Derivatives
do not act on them. [Mass.lean](Mass.lean) proves the ordered product
identity `mass_reduction` for every finite core and arbitrary associative
ring with central mass coefficients.

**⟨1⟩1. Apply T at one site.** Let $B_i=\Gamma_i P_i$. In §3's notation
$s_i=L_i P_i=\delta P_i-w$ and $v_i=w$. Thus the first-order slot is
$B_i\delta P_i$. At second order the disjoint pair and the prepared
two-loop root respectively give

$$
B_i(\delta P_i-w)\delta P_i,\qquad
B_i[(\tau+w\delta)P_i-u+u].
$$

Their sum is $B_i(\delta^2P_i^2+\tau P_i)$ by W. The two-loop root
uses one attachment site in `arrange core 1` even though its order in
$a$ is two. This root represents all of §1's two-loop rows with their
children, after projection.

**⟨1⟩2. Form the ordered product.** Multiplication at two different
sites gives first-order insertions in their original order. Since
$\partial_m P=P^2$ and $\partial_m^2P/2=P^3$, the one-site terms in
⟨1⟩1 and all distinct pairs are exactly the Taylor coefficients.
Explicitly, prepend a site $B=\Gamma P$ to a tail with coefficients
$(C,C',C''/2)=(c,d,h)$. The resulting triple is

$$
(Bc,\ BPc+Bd,\ BP^2c+BPd+Bh).
$$

This is `jet`. Induction from $(1,0,0)$ and the degree-zero, one and two
convolutions of §3 proves the formula. The identity holds before taking
the trace when the cut is before the root block. If the root lies
inside a vertex, cyclically rotate the trace to that cut first.

**⟨1⟩3. Sum over cores.** Given $k=2$, the empty forest leaves $A_3$,
a single one-loop mark leaves a two-loop core and all remaining forests
leave a one-loop core by F. Completeness and unit multiplicity follow
from C and the parent attachment count. Summing ⟨1⟩2 by linearity gives
M. **QED.**

For the shared convention let $R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon)$.
Strip $-m^4 R^L/(8\pi^2)$ and write the coefficient of $z^n$ as $b_{L,n}$,
where $z=e^2 F_{+\mu\nu}F_+^{\mu\nu}/m^4$. At fixed $eF$ a single-scale
term has mass exponent $\lambda_L=4-4n-2L\epsilon$. Thus in units
$-m^4 a^2 R^3 z^n/(8\pi^2)$ the order-two answer is

$$
 b_{3,n}+\frac{z_1}{R}\lambda_2 b_{2,n}
 +\left[\frac{z_2}{R^2}\lambda_1+
 \frac{z_1^2}{2R^2}\lambda_1(\lambda_1-1)\right] b_{1,n}.
$$

The falling factor uses $m^2\partial_m^2=(m\partial_m)^2-m\partial_m$.
Take $z_1/R=-(3-2\epsilon)/(4\epsilon(1-2\epsilon))$ as external
input, the abelian one-loop coefficient in
[Melnikov and van Ritbergen, Eq. (39)](https://arxiv.org/pdf/hep-ph/0005131#page=10).
Keep $z_2$ symbolic in the sector without a further fermion loop. The
mass scheme matters even in the finite part, as in the two-loop study of
[Dunne and Schubert](https://arxiv.org/abs/hep-th/9907190). This calculation
does not determine the integrals, the value of $z_2$, or the actual
cancellation of all regulator poles in the integrated amplitude.

**Exact replay.** [operators.py](operators.py) uses rational $2\times2$
matrices, a fixed linear projection and three nonzero momentum shifts.
It checks both bare Ward triples and the five nested insertions, projects
each parent term separately, then evaluates the literal ordered chains
for every $N=4$ forest. For each contracted core it independently shifts
the inverse matrices and computes their adjugate divided by determinant
in a truncated series. All 108 terms at $k=1$ and 1,926 at $k=2$ agree
after grouping per core. The sample values
$\delta=-1,w=-4/7,\tau=-33/245$ test the algebra only. Deleting a nested
term fails replay. Omitting $w\delta$ changes order two by a nonzero
multiple of the first derivative.

## 6. Which representatives may share work?

**Claim R.** Consider terms built from leaves, ordered joins and local
subtractions. A label includes all data read by the corresponding rule.
A relabelling $\rho$ acts forward at every node. Let $E$ evaluate a term
and $\tau_t$ act on its open result. Evaluation commutes with transport
at **every subterm** iff the three local operations commute on reachable
inputs. Complete weighted batches can then be evaluated once per
representative. See [Transport.lean](Transport.lean).

**⟨1⟩1. Prove the criterion** (`reuse_iff`). Necessity follows by
applying $E(\rho t)=\tau_t E(t)$ to a leaf, then a join and a subtraction,
substituting the same equality for each child. Conversely induct on the
term. Use the leaf equation at the base. Replace the children by their
transported values, then use the join or subtraction equation at the
parent. Restricting to reachable inputs is important for necessity.

**⟨1⟩2. Check the inventory** (`weighted_replay`). Give each occurrence
an ID, including its embedding, and require the concatenated batches to
be a permutation of the whole input list. Within a batch with representative
$t$, replay $\rho_i t=t_i$ for each ID. By ⟨1⟩1 and invariance of addition
under permutation, its contribution is
$\sum_i c_i\,\tau_{i,t}(E(t))$. If the action is trivial this reduces
to $(\sum_i c_i)E(t)$ by distributivity (`scalar_fibre`). A sign can
be included in $c_i$. No averaging or division by a class size occurs.
This proves R. **QED.**

**Application.** For a local root, cut at its incoming electron leg,
rename its internal pairs in order and retain the full marked template.
The unique free photon, if any, becomes a formal port. The template is
an open operator. Reattach that port to its actual label or chord, keep
the ordered spinor indices and insert the operator at the routed momentum
of that occurrence. The projector and scheme must be the same throughout.
In this sector §4 supplies the form of the operator. Equivariance of
regularised integration and projection is an input. An arbitrary momentum
change or numerator rewrite still needs its own witness.

For example, at $N=4,k=2$ the 1,296 nonempty forests request 1,488
maximal-root attachments since 192 forests have two roots. They use 18
open templates. The one-loop self and vertex templates have respectively
576 and 528 occurrences. Each of the 16 remaining templates has 24,
including a separate template for every possible inner embedding.
[operators.py](operators.py) replays this partition and rejects both a
repeated ID and a swap between the two children of `abab`. These numbers
count uses of local operators, without identifying their outer integrals.

**Failure examples.**

- The rooted words `0123abab` and `0a1b2a3b` have identical chord
  order. The first has six forests and the second only the empty one.
  Even on the first word, marking the left or right triple gives different
  insertion sites with the same original graph denominators.
- For $G^2=1$ the inverses of $3I\pm G$ have the same scalar denominator
  $8$ but numerators $3I\mp G$. The upper-left projection in the matrix
  test distinguishes them. Transporting only denominators is insufficient.
- A nonzero defect $v-w$ survives already at degree one in T. A residual
  term from a missing wavefunction–mass product survives at degree two.
  Matching the number of unweighted signs cannot repair either defect.

## 7. A recurrence for all nested forests

**Claim A.** The same contraction gives an exact all-$k$ count including
overlaps as alternative choices and nesting of arbitrary depth. Let $t$
count chords and $y$ selected nodes. Write $S,V$ for the series of open
self-energy and vertex intervals **with their root selected**.
Let $c_j$ count pairings of $2j$ ordered sites with every cut crossed,
and $p_j=(2j-1)!!$, including $p_0=1$. Then

$$
\begin{aligned}
c_h &= p_h-\sum_{j=1}^{h-1} c_j p_{h-j},\\
S &= y\sum_{j\ge1} c_j t^j (1+V)^{2j}(1-S)^{-(2j-1)},\\
V &= y\sum_{j\ge1} (2j-1)c_j t^j (1+V)^{2j+1}(1-S)^{-2j},\\
F_N &= \sum_{j\ge0} W_j(N)t^j
           \left(\frac{1+V}{1-S}\right)^{N+2j}.
\end{aligned}
$$

**⟨1⟩1. Count bare open cores.** Split a pairing at its first closed
nonempty prefix. The prefix has every cut crossed. The suffix is an
arbitrary pairing. Subtract the possibilities for a proper prefix to
obtain $c_h$. A single free photon can be inserted in exactly $2h-1$
internal gaps. Deleting it leaves the cut test unchanged.

**⟨1⟩2. Contract maximal proper children of an open root.** By F they
are disjoint intervals. Partition the line into these blocks and singleton
sites. Each block exports zero or one photon. If a pair straddles two
blocks, both endpoints must be exported by §1 ⟨1⟩2. There are at least
two blocks since a child cannot occupy the entire line.

> **⟨2⟩1.** A cut inside a block is covered by that block. Across a block
> boundary, a chord crosses iff a surviving label appears on both sides.
> Thus flattening the blocks preserves the inter-block test
> (`flatten_iff` in [Contraction.lean](Contraction.lean)).
>
> **⟨2⟩2.** A terminal block with no export would expose an uncovered
> cut. Conversely, when both ends export, every block boundary gives a
> nontrivial cut of the exported word and every cut of that word lifts
> to one between blocks. Hence the core is covered and self insertions
> occupy only internal gaps, with the converse also true (`contract_path`).

**⟨1⟩3. Rebuild uniquely.** By ⟨1⟩2 the exported core has at least one
chord and the same number of free photons as the root. Place zero or
one selected vertex block at each site and a sequence of selected selves
in each internal gap, retaining their individual forests in order. Rename
all internal chords freshly and attach the exported ports. This is inverse
to ⟨1⟩2. A new unselected UV subgraph spanning blocks causes no constraint.
There are $2j+e$ sites and $2j+e-1$ gaps for $e=0,1$. Counting the selected
root as $y$ gives both open equations. Every recursive child has strictly
lower order, establishing uniqueness coefficient by coefficient.

**⟨1⟩4. Close the circle.** Contract all maximal roots, retaining the
fixed photons. Now the number of gaps equals the number of sites by C,
which gives $F_N$. This proves A. **QED.**

[counts.py](counts.py) computes these coefficients by integer convolution.
It compares each open polynomial through $h=4$ with explicit pairings,
subintervals and compatible families. For $N=4,k=3$ the closed polynomial
$7560+14400y+11136y^2+3216y^3$ agrees with all 36,312 explicit forests.

## 8. The extra vertex gives a Ward induction

**Claim I.** Assume §4's regulated QED rules and the same pole,
residue and Thomson projections at each order. In this sector the
*prepared* open self-energy and vertex sums have a common extra factor
$Z_2$. Their finite Ward difference then determines equal local vertex
and wavefunction coefficients at the next order. The closed circle
retains only the mass substitution. No higher-order equality of the
two local coefficients is needed as an independent premise.

**⟨1⟩1. Induct on the chord order $h\ge1$.** Suppose all orders less
than $h$ have been projected. Write $Z=1+W$ for their field series and
$\Delta$ for their bare mass shift. Start with $Z=1$, $\Delta=0$.
In a prepared root of order $h$, A leaves a bare core of order $j\ge1$.
Consequently only orders through $h-j<h$ can occur on its sites.
All subsequent equalities for that core hold in the series ring modulo
$a^{h-j+1}$. These finite series have geometric inverses whenever the
constant term is one.

**⟨1⟩2. Sum the children.** Use the sums of projected open roots, with
their descendants, as the relative local operators $S,V$. This step
uses the ordered reattachment in A and linearity in each local input.
The quadratic term of §4 and the induction hypothesis give

$$
M=\Delta P,\qquad S=-W+(1+W)M,\qquad V=W.
$$

> **⟨2⟩1.** Thus $1-S=(1+V)(1-M)$. Pair each outgoing line with the
> preceding vertex correction, which is central relative to the original
> vertex. Summing the sequence of self insertions gives
>
> $$
> P(1-S)^{-1}(1+V)=P(1-M)^{-1}=(D-\Delta)^{-1}.
> $$
>
> The ring equalities are `all_orders` and `shifted_inverse` in
> [Ward.lean](Ward.lean). The ordered factors are retained.
>
> **⟨2⟩2.** An open core has one fewer line than vertices. Its final
> vertex is left with $Z$ (`terminal_factor`). A circle has no such
> leftover. The extra factor is independent of the number of internal
> insertions in the bare core.

**⟨1⟩3. Insert the external photon.** On each shifted line the inverse
difference is still $G$, since $\Delta$ is independent of the external
momentum. Subtract the shifted open chain by telescoping over all its
internal gaps (`telescope`, `prepared_ward`). The result is the sum of
photon insertions on the mass-shifted chain times the same final $Z$.
By A ⟨1⟩1, deleting the free photon of a bare vertex core is inverse to
choosing such a gap of a bare self-energy core. Applying ⟨1⟩2 to the
vertex core includes the corrections on that photon itself. Thus the
two sides contain precisely the respective prepared sums, including
the terms where the free photon belongs to a child.

**⟨1⟩4. Project at order $h$.** Sum ⟨1⟩3 in the same routings and
take the order-$h$ part after restoring each $a^j$. The zero-transfer
projection identifies the vertex correction with minus the self-energy
slope as in W. Hence `on_shell` gives $v_h=w_h$. The constant insertion
$c_h^{\rm loc}$ fixes the next mass coefficient uniquely by

$$
\Delta_h=c_h^{\rm loc}-\sum_{i=1}^{h-1} w_i\Delta_{h-i}.
$$

This extends the inductive data. For an open line the prepared sum is
$Z$ times the bare open sum at $m+\Delta$ order by order. For the circle
⟨1⟩2 leaves just the bare sum at $m+\Delta$. **QED.**

[prepared.py](prepared.py) checks this induction in an independent
integer matrix model. It projects each open forest separately using
an explicit product derivative for the slope. At each order it compares
both the finite difference and the zero-transfer derivative with the
vertex sum. It also recomputes both open sums from undecorated cores
with shifted propagators and one extra $Z$. The test covers 2, 16, 214
and 3,448 open forests at orders one through four. These matrices test
the algebra and multiplicity. The embedding bijection and order induction
above are paper arguments using Lean's cut, transport and ring lemmas.
The analytic limits, linearity of the physical projector and identification
of the Feynman rules with these operations remain hypotheses.

## 9. What computation disappears?

For $k=2$ the nonempty column follows from §2. The mass-placement
column counts the surviving one-loop insertion on each two-loop core,
one second-order mass shift per gap and one weak composition of two
first-order mass insertions on each one-loop core. The last column
counts the three derivative requests of M, one per two-loop core and
two per one-loop core. Here $U=N!$.

| $N$ | Nonempty forest terms | Mass placements | Core derivatives |
|---|---:|---:|---:|
| general | $(N^2+5N+18)U$ | $(N^2+4N+5)U/2$ | $W_1+2W_0$ |
| 4 | 1,296 | 444 | 72 |
| 6 | 60,480 | 23,400 | 2,760 |
| 100, in units of $99!$ | 1,051,800 | 520,250 | 5,052 |

The derivative route therefore replaces 1,296 requests by 72 at four
photons, avoiding 1,224 explicit subtraction terms. These are counts of
symbolic requests. They exclude the common $W_2$ bare terms, the work
to obtain on-shell constants and the cost of evaluating any integral.
The single-scale specialisation can apply the three scalar factors
directly to already summed lower-loop coefficients. No timing or
master-count improvement follows from these numbers alone.
