# A checked calculation on a million duality defects

[Guide](../defects.md) · [Analytic derivation](defect.md) ·
[Rust producer](../../src/defect/trace.rs) ·
[Typed checker](../../lean/Canon/DefectTrace.lean) ·
[Text adapter](../../lean/DefectReplay.lean) ·
[Cross-language tests](../../tests/defect_replay.py)

The [crossed calculation](crossed.md) gives F, R, U and η. Here we fix one
species, a sign tuple and the stated vertex bases. The initial state has one
channel per disjoint pair, either the vacuum or the fermion. An operation is
a signed adjacent exchange or the selection of one outcome of a two-strand
parity measurement. A selection changes the state and can fail. The recorded
outcomes are part of the input.

The checker computes a signed perfect matching. Its correctness statement
speaks about wave functions on pair coordinates. A run succeeds precisely
for the allowed list of operations, from the stated initial state.
Acceptance also checks every row of the final matching and the number of
halvings. A separate theorem handles an operator on a whole sector of
dimension $2^{499999}$ without generating its braid word.

## 1. Coordinates and local operators

**Assume** $2n$ identical defects, the published F and R tables with any of
their eight sign choices, and coefficients in a nonzero commutative ring with
$\zeta^8=-1$ and the specified inverse of $\zeta^2+\zeta^{14}$. Over the
complex numbers use $\zeta=\exp(2\pi i/16)$. Write $I=\zeta^4$ and
$x=s\,s_\psi$ with species $s$. All indices start at zero. Sign bits represent
powers of $-1$.

**Claim** The coordinate formula for each adjacent exchange is the one
obtained by recoupling. A crossing transports the Majorana operators by a
signed transposition. It preserves the total charge.

**⟨1⟩1. Paired basis.** In [Defect](../../lean/Canon/Defect.lean) a pair
has exactly the two channels $1,\psi$. Products of these channels have the
single output given by XOR. Strip off the first pair and induct on the
other pairs. The remaining labels force every output and total
(*coordinates*). For a nonempty string, specifying the total determines
the first bit uniquely from the others (*encoded*, *complete*). The empty
string has just the vacuum path. Thus for $n>0$ the two spaces have
dimension $2^{n-1}$ each.

**⟨1⟩2. Exchange blocks.** Put $r_0=R^{ss}_1$ and
$a=r_0\zeta^{-2x}/\sqrt2$. Within a pair, the table gives
$r_b=a(1+Ix(-1)^b)$ (*within*). To expose the middle two leaves of two
pairs, their grouping changes at no extra phase (*regroup*).
Multiply the two actual rows of $F^{sss}_s$ through the diagonal R
matrix, once for each intermediate channel. The diagonal is $a$, and each
off-diagonal is $Ixa$ (*across*). This uses the transpose as inverse in
the published real orthogonal gauge. The two pair bits change together
by ⟨1⟩1. The proof checks each scalar equation by coefficient comparison,
then applies [Root.same_sound](../../lean/Canon/CrossedNumber.lean).
Changing the ambient vertex bases can change these coordinate formulas.

**⟨1⟩3. Clifford representation.** Write $b^j$ for $b$ with bit $j$
toggled, and $p_k(b)$ for its prefix XOR before $k$. On wave functions
extended by zero outside the register, define

$$
 (\gamma_i v)(b)=(-1)^{p_{\lfloor(i+1)/2\rfloor}(b)}
 (-I)^{i\bmod 2}v(b^{\lfloor i/2\rfloor}).
$$

> **⟨2⟩1.** A toggle changes a prefix exactly when its index is strictly
> inside it (*pref_toggle*). Applying a generator twice cancels both
> toggles. The prefix sign changes only at an odd index, cancelling
> $(-I)^2$ (*gamma_sq*).
>
> **⟨2⟩2.** For two distinct indices, exactly one toggle changes the
> other's prefix. The toggles commute, proving anticommutation
> (*gamma_anti*).
>
> **⟨2⟩3.** Hence $P_{ij}=-I\gamma_i\gamma_j$ squares to one for $i\ne j$.
> Substitution gives $P_{2j,2j+1}=Z_j$ and
> $P_{2j+1,2j+2}=X_jX_{j+1}$ (*probe_even*, *probe_odd*). By ⟨1⟩2
> the exact exchange is $B_i=a(1+x\gamma_i\gamma_{i+1})$
> (*exchange_even*, *exchange_odd*). Neither term changes total parity
> or the unused tail bits (*exchange_closed*). See
> [DefectClifford](../../lean/Canon/DefectClifford.lean).

**⟨1⟩4. Transport.** The factor $a$ is a unit (*diagonal_unit*).
Removing it leaves $T_i(x)=1+x\gamma_i\gamma_{i+1}$. Opposite directions
multiply to two (*rotate_inverse*), a unit by *twice_inverse*. Commute
each generator through this expression using ⟨1⟩3. Conjugation sends
$\gamma_i\mapsto-x\gamma_{i+1}$, $\gamma_{i+1}\mapsto x\gamma_i$ and fixes
the rest (*transport*). Two transports give *move_probe* including both
endpoint signs. Distant exchanges commute, and expanding both three-step
products with ⟨1⟩3 gives the same operator even with the scalar restored
(*rotate_distant*, *exchange_artin* in
[DefectBraid](../../lean/Canon/DefectBraid.lean)).
Moving the right endpoint left using the direction giving effective
$x=1$ transports a distant probe to the adjacent one without a sign
(*distant* in [DefectProtocol](../../lean/Canon/DefectProtocol.lean)).
QED by ⟨1⟩1–4.

## 2. Measurement semantics

**Assume** a nonzero wave as above. Write $s(i,j)$ for the eigenvalue
of $P_{ij}$ on a matched pair, in that order. Reversing the pair negates
it. A selected sign $o$ at $i,j$ acts by $Q_o=1+oP_{ij}$, twice the actual
projector.

**Claim** Each indicated deterministic or fair selection in a valid ledger
has its stated probability. Every surviving pair sign is updated correctly.

**⟨1⟩1. Known pair.** If the sign agrees, substitution gives $2v$.
The opposite sign gives zero (*definite*). Two is invertible, so a
nonzero wave cannot have both signs (*unique_outcome*).

**⟨1⟩2. Different partners.** Suppose the partners are $i,k$ and $j,l$.

> **⟨2⟩1.** $P_{ik}$ anticommutes with $P_{ij}$ by part 1. Thus
> $P_{ik}Q_o v=s(i,k)Q_{-o}v$ (*branches*). Neither branch can vanish
> since that would kill both and their sum $2v$ (*post_live*).
>
> **⟨2⟩2.** $P_{ij}Q_o v=oQ_o v$. Disjoint checks commute with the
> projection (*post_eigen*, *unchanged*). Moreover
> $P_{ik}P_{jl}=-P_{ij}P_{kl}$ by anticommutation. Substitute the old
> eigenvalues and the selected sign, giving
> $s(k,l)=s(k,i)o\,s(j,l)$ (*repair*). See
> [DefectMeasure](../../lean/Canon/DefectMeasure.lean).

**⟨1⟩3. Weights.** For probability, use the usual complex squared absolute
value. [DefectBorn](../../lean/Canon/DefectBorn.lean) requires only the
scalar laws listed in *Square*.

> **⟨2⟩1.** Sum over all binary words by branching on the last bit.
> A toggle exchanges the two halves or preserves both as permutations
> by induction (*sum_toggle*). The sign and $I$ factors leave squared
> modulus unchanged. Thus every in-range probe preserves this finite sum.
> Summing the scalar parallelogram law gives the vector law (*born*).
>
> **⟨2⟩2.** By ⟨1⟩2 the two squared masses are equal, and the
> parallelogram law makes their sum four times the original mass.
> Each is twice the original mass (*half_mass*). Restoring the factor
> $1/2$ in $Q_o/2$ divides the mass by four. Thus each outcome has
> conditional probability $1/2$. By ⟨1⟩1 the other possibilities are
> probabilities one and zero. The unified theorem is *probability*.
> Multiplying the conditional probabilities yields $2^{-H}$ for
> $H$ fair selections. QED.

## 3. Typed replay and the trust boundary

**Claim** [DefectTrace](../../lean/Canon/DefectTrace.lean) accepts
exactly the executable sequences with correct claims, on the given
labelled input and in this operation fragment.

**⟨1⟩1. Representation.** In
[DefectLedger](../../lean/Canon/DefectLedger.lean), *Realises* requires
one in-range partner different from each endpoint, the reverse entry with
the opposite sign, all listed eigenvalue equations, and a nonzero wave.
The initial vector is the delta function on the listed bits. The adjacent
Z formula of part 1 proves every initial equation (*initial_realises*).

**⟨1⟩2. One step.** An exchange permutes the endpoints and multiplies the
signs by the two transport signs. A measurement reconnects four endpoints
as in part 2. Only those endpoints need writing. Every write is computed
from the same input ledger, so coincident updates agree (*patch_read*).
The old reverse entries ensure no unmodified endpoint points into the
changed set. Thus the representation survives (*cross_realises*,
*cut_realises*). Every successful transition is licensed by a parity
eigenvalue or an anticommuting witness (*advance_sound*). Conversely,
the two licenses are incompatible by part 2, and a licensed transition
succeeds (*advance_complete*).

**⟨1⟩3. Sequences.** Induction on the operation list gives *run_sound*,
*run_complete* and *run_exact*. A replay also checks the count of fair
flags and compares the entire array of rows in increasing order of the
smaller endpoint (*mem_rows*, *check_iff*, *check_sound*). Each projection
toggles two in-range bits or none, so the state remains on the original
charge slice (*post_supported*, *trace_charge* in
[DefectSector](../../lean/Canon/DefectSector.lean)). QED.

**Corollary.** Paired projectors suffice to exchange distant defects and
determine the contribution of a simple alternating cycle to an overlap.

**⟨1⟩1.** In [DefectProtocol](../../lean/Canon/DefectProtocol.lean),
the three doubled projections for $i\to a$, $a\to j$ and restoration of the
$a\to b$ sign expand to $2(1+uv\gamma_i\gamma_j)$ on the initial wave.
The terms linear in a single incident probe cancel by anticommutation with
the original ancilla probe. The ordered product of the other two probes is
$\gamma_i\gamma_j$ (*join_probe*, *measurement_exchange*). Here $u,v$
are oriented outcomes, so a recorded $j\to a$ outcome must be negated
when used as $a\to j$.

**⟨1⟩2.** Shrinking a simple alternating cycle of $r$ original edges
performs $r-1$ fair steps by part 2. Induction multiplies the signs along
the path and leaves one definite edge (*open_path*). The last step succeeds
if and only if the product around the oriented cycle is negative (*cycle*).
Thus each cycle contributes $2^{1-r}$ or zero. Multiplying over disjoint
cycles recovers [claim D](defect.md#d-cycles-decide-overlaps-and-charges).
QED.

## 4. A full twist on one million defects

**Claim** On every fixed-charge sector of a million defects, the positive
full twist acts by a single scalar.

**⟨1⟩1. Powering.** [DefectPower](../../lean/Canon/DefectPower.lean)
represents forward transport by a position and a sign. Signs add by XOR.
Composition and iteration preserve the intertwining relation
(*Tracks.comp*, *Tracks.iterate*). In any cycle of length $p$, first
accumulate the sign on complete turns, then on the prefix of length
$(k+n)\bmod p$, and remove the sign of the starting prefix of length
$k$. This is *jump*. The same equation applies to the inverse map used
by the Rust origin table.

**⟨1⟩2. Full twist.** For $m+1$ strands, sweep the last one to the
front. It acquires $x^m$, and each other strand advances one place
with sign $-x$ (*sweep_last*, *sweep_next*). After $m+1$ sweeps the
product on each strand is $(-1)^m$, which is negative for even strand
count (*full_twist*). Thus each bilinear is fixed. At $m=999999$
theorems *million* and *million_channel* give the signed action after
$999999000000$ elementary exchanges. Repeating the full twist $10^{30}$
times restores even the one-strand signs.

**⟨1⟩3. Commuting means scalar.** Use
[DefectSector](../../lean/Canon/DefectSector.lean).

> **⟨2⟩1.** Any linear map commuting with every probe commutes with the
> one-bit masks $(1\pm Z_j)/2$. Applying all masks at an output word
> leaves just its input amplitude times a delta function. This makes
> the map diagonal inside the register (*truncate_eq*, *diagonal_at*).
>
> **⟨2⟩2.** The map also commutes with probes flipping bit zero and
> any other bit $j$. Their nonzero coefficients cancel by the involution
> equation, so the diagonal values agree across these flips
> (*across_diagonal*). Align the bits from the end back to the first.
> The last remaining bit agrees by equality of the total charge
> (*connected*). Thus the diagonal is constant on each sector (*scalar*).
>
> **⟨2⟩3.** The product of exchange operators is linear and preserves
> each sector by part 1. Apply ⟨1⟩2 and ⟨2⟩1–2. The result
> *million_scalar* holds for every superposition in the sector.
> It cannot annihilate a nonzero state (*million_live*). The scalar
> itself is left symbolic. QED.

## Reproduction and limits

From the repository root with Cargo and Lake on PATH, run

    python3 tests/defect_replay.py --million
    cargo build --locked --example defect
    python3 tests/defect_oracle.py target/debug/examples/defect
    target/debug/examples/defect --trace 1000000 13 | python3 tests/defect_oracle.py -

The replay test builds the typed checker and compares both executables.
The pinned million-strand fixture has 812513 operations, 250004 halvings
and 500000 output rows. The kernel proves the **general** checker theorem.
Executing it on the text is a checked example. Parsing, I/O, resource
limits, generated machine code and equivalence of the two implementations
are outside the theorem. The Lean model covers ordered pair probes and a
single alternating cycle with explicit disjointness hypotheses. Extraction
of all cycles, the exact Rust data layout, and the full projective comparison
algorithm including the four-strand exception have analytic proofs and
independent tests. Neither implementation tracks the global phase of
the state. Changing the two signs that disappear from the projective
action cannot be certified or detected from these outcome traces.
