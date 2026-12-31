# A labelled four-photon benchmark

Start from the ordinary free electron propagator with one momentum shift
at each vertex. For the leading all-plus amplitude, the **420 adjacent
words give twice the AABB integral and the 210 crossed words give the
ABAB integral once**. Each statement holds on every master coefficient
as a rational function of $d$, before Laurent expansion. No background
propagator, phase or field-dependent kernel enters the construction.

The [programme](../../../docs/qed-programme.md) selects the local 1PI term
with one directed electron circle. The [master basis](../masters/README.md)
and [helicity convention](../selfdual/README.md) are shared with the
other calculations. The comparison tests the passage from diagrams to
a constant field on a physical, nonzero forward projection. It does not
test a general momentum-dependent amplitude.

## Replay

From this directory use Python 3.10+ and the pinned Lean toolchain.

```bash
nice -n 12 bash check.sh --quick
nice -n 12 bash check.sh --emit /tmp/labelled-output
nice -n 12 bash certify.sh /tmp/labelled-output
```

The first command checks the three Lean modules, the full word inventory
and literal lower-loop sums. The second runs the complete calculation
and writes `z2.json` and `z2.first.json` to a **new** directory. Omit
`--emit` to run the same checks without writing. The files are the actual
labelled sums, including the factor two on AABB. The last command builds
the [Lean IBP checker](../ibpcert/Main.lean) in a temporary directory,
generates common scales and replays both lists. A failed or interrupted
run establishes no claim. The generated inputs are completely specified
by [check.py](check.py), [diagrams.py](diagrams.py) and [project.py](project.py).

| Three-loop channel | Words | Orbits of size 2, 4, 8, 16 | Taylor terms | Constant rows | Quartic rows | Quartic square orbits |
|---|---:|---|---:|---:|---:|---:|
| AABB | 420 | 0, 7, 15, 17 | 255,088 | 390 | 3,589 | 1,828 |
| ABAB | 210 | 1, 4, 10, 7 | 620,138 | 618 | 11,550 | 2,240 |

Count each nonzero representative monomial once after the numerator and
denominator series are multiplied, with orders zero and four retained.
A scalar row combines all contributions with the same six signed powers.
The square acts only on these final powers. The independent enumeration
saves 569 of 630 symbolic traces. The [background calculation](../background/README.md)
has two skeletons and 1,293 and 3,637 quartic rows, respectively.
These are counts of different representations, not timing comparisons.

The compiled replay on the two quartic lists visits 9,649 and 9,827
reduction rows, with 27,737 and 41,065 edges at scale degrees 65 and 67.
[Replay.lean](../ibpcert/Replay.lean) proves conditional correctness of
the checker. This is a compiled evaluation. Its trusted inputs include the
scalar lists, parsing and the analytic hypotheses of
[Rules.lean](../ibpcert/Rules.lean). The Lean modules here prove the
algebraic steps below. The enumeration, correspondence of Python to those
steps and numerical identities on the generated lists are executable
evidence. Lean does not derive the lists from QED.

## Claim and hypotheses

Use massive spinor QED in Feynman gauge, four external dimensions, internal
$d=4-2\epsilon$ and even Clifford traces with $\operatorname{tr}1=4$.
Use the continued Lagrangian sign $+\operatorname{Tr}\log D$, where
$D=1+\gamma\cdot(\partial+ieA)$ in mass units. Assume the Wick rule,
charge conjugation, cyclic regulated traces, translation and rotation
invariance and meromorphic continuation of the Taylor coefficients.
Internal photons carry independent momenta, with no external momentum
in their denominators. Assume the local soft coefficient is obtained by
expansion of the massive lines at fixed internal momenta, with scaleless
integrals set to zero. This assumption excludes nonlocal propagation.
The span of invariant tensors by delta pairings, the continued Gaussian
and beta integrals and the stated master reduction identities are inputs.

**Claim.** With these hypotheses the directed sum supplies the bare
quartic coefficient on the following helicity slice, including the
normalisation of the four labelled waves. Write $a=e^2/(4\pi^2)$,
$R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon)$ and strip
$-m^4a^{L-1}R^L/(8\pi^2)$ as in [matching](../matching/README.md).
The coefficient of $(e^2F_+\cdot F_+/m^4)^2$ is the labelled sum divided
by $128\cdot4^{L-1}$ and by $\Gamma(1+\epsilon)^L$.

### ⟨1⟩1. Fix the physical projection

**⟨2⟩1.** Put $s=1/\sqrt2$ and take Euclidean covectors
$k=s(0,0,1,i)$, $l=s(0,0,1,-i)$,
$E=s(1,-i,0,0)$ and $F=s(1,i,0,0)$. Their only nonzero scalar
products are $k\cdot l=E\cdot F=1$ and their transposes. Use the
all-outgoing waves with momenta $(xk,yl,-xk,-yl)$ and polarisations
$(E,F,E,F)$. Momentum is conserved for independent $x,y$. Under
$x^0=-ix^4$ the two opposite pairs give real null momenta with two
incoming and two outgoing legs. The polarisation vectors are complex.
Both wedges are Euclidean anti-self-dual, the continuation of the chosen
Minkowski plus helicity ([Diagram.lean](Diagram.lean), `frame`).

**⟨2⟩2.** For $F_i=i k_i\wedge\epsilon_i$, each contraction across the
two beam directions is $-2(\pm x)(\pm y)$, including the two Fourier
derivatives. Contractions on one direction vanish. In
$[(\sum t_i F_i)^2]^2$ each unordered matching appears eight times by
pair orientation and order. The coefficient of $\prod t_i$ is therefore
$8(4+0+4)x^2y^2=64x^2y^2$ (`quartic`). The ordinary vertex is $i$
times the local matrix element. No further factorial is present.

**⟨2⟩3.** A contracted photon is a commutator $[D,H]$ with a scalar
plane wave. With $S=D^{-1}$ and $HV=VH$ one has
$S[D,H]SV=[H,SV]$. Summing all placements in a remaining ordered
product telescopes to the commutator with that product. Its integrated
trace vanishes (`ward_site`, `ward`, `ward_zero`). This uses the
complete placements, including both chord patterns for an internal
photon. External replacements also vanish directly on the wedges.
The direct integral test below checks cancellation of the constant term.

### ⟨1⟩2. Keep the directed multiplicities

**⟨2⟩1.** Let $h=L-1$. The logarithm has sign minus and divisor $4+2h$
at this even order with the $i$ at each vertex left in the numerator.
Fix photon 0 first. Its possible positions cancel the divisor. Name
internal chords by first occurrence and retain all three remaining
external labels. Permuting distinct endpoints before forgetting their
names gives $(3+2h)!/(2^h h!)$ directed words, since chord permutations
and the two choices at each end are the whole fibre. [diagrams.py](diagrams.py)
compares this multiset with [forests.words](../forests/forests.py) **for
every word**. Each word has unit weight and its spanning circle guarantees
1PI. No reversal quotient enters the Feynman rule.

**⟨2⟩2.** On this frame the label permutations $j\mapsto\pm j+b\bmod4$
swap beams or reverse the signs of $x,y$. A simultaneous swap of $E,F$
preserves the Gram matrix. At bidegrees $(0,0),(2,2)$ all signs are
positive. Reversing the circle transposes and conjugates the product,
reverses the electron momenta and gives an even number of minus signs
from the vector vertices (`reversal`). Cyclic shifts and dummy chord
renaming include rerouting the integration variables. Partition by the
smallest rooted image, check equality of each fibre with its generated
orbit, then weight by its actual cardinality (`permute`, `batch`, `reuse`,
`counts`). This leaves 2, 8 and 61 representatives.

**⟨2⟩3.** Rotational scalar products require equal counts of $k,l$.
Swapping 0 and 2 gives the opposite sign at $(1,1)$, cancelling the
whole sum (`odd_cancel`). Thus the first possible term after the constant
is $(2,2)$. At one and two loops the script also calculates all 6 and 60
words literally through $(2,2)$. Both lower orders cancel. Blind even
weighting of the odd term instead gives $8/5$ at one loop. Removing one
box also breaks the constant cancellation. QED.

### ⟨1⟩3. Trace free propagators and take the Taylor coefficient

**⟨2⟩1.** Assign the four unshifted momenta $P_j=p,p+q,p+r,p+q+r$
in binary order. Toggle the low or high bit on the corresponding
photon. Start with zero bits except on ABBA, where starting at 1
reverses $q$ and eliminates the fourth corner. Accumulate external
shifts along the directed word. Each outgoing propagator has momentum
$K=P_j+u x k+v y l$ for signed integers $u,v$ and contributes
$(1-i\gamma\cdot K)/(1+K^2)$.

**⟨2⟩2.** Adjoin a mass generator $M^2=1$ anticommuting with the
original gamma matrices and set $\Gamma(v)=i\gamma(v)M$. The extended
Clifford form has one extra positive direction. Put $X=M+\Gamma(K)$.
Then $\Gamma(v)X=i\gamma(v)(1-i\gamma(K))$
([Trace.lean](Trace.lean), `massive_site`).
Use the normalised even trace on the enlarged algebra. For a list of
slashes $w$ with product $C(w)$ define
$B_P([])=0$, $B_P(vw)=C(w)P(v)-v B_P(w)$. Anticommuting the first
photon to its mate gives

$$
\sum_{\mu=1}^d \Gamma_\mu C(w)\Gamma_\mu
=(-1)^{|w|}d C(w)+2B_P(w).
$$

Here $P$ projects onto the original $d$ directions. Indeed each
anticommutator moves the struck slash to the former right photon
position after projection. A full pass gives the first term
(`across`, `one_axis`, `crossed_add`, `sandwich_step`, `photon_sum`).
In particular $P(X)=X-M$ (`project_mass`). Letting the photon contract
the mass direction fails the ordinary trace test on `0aa123`.

**⟨2⟩3.** For the unsummed slashes anticommute the first through
the odd remaining list. Cyclicity makes the full pass minus the
starting trace. Dividing by two gives the alternating dot-product
pairing recursion (`close_trace`, `trace_pairs`), seeded by 4.
[ordinary.py](ordinary.py) checks the result on each representative
at $d=6$ and fixed finite shifts. It expands the original numerator in
the ordered basis $(\gamma_1,i\gamma_2,\ldots)$, accumulating signs
from crossings and basis squares, and sums the photon axes explicitly.
This independent finite sample includes spectator momenta.

**⟨2⟩4.** By ⟨2⟩1–3, extended electron dots are $1+K_i\cdot K_j$.
For each line write $D_j=1+P_j^2$,
$\Delta=2u x P_j\cdot k+2v y P_j\cdot l+2uvxy$.
Work modulo $(x^3,y^3)$. Since $\Delta^5=0$, the reciprocal is
$D_j^{-1}\sum_{a=0}^4(-\Delta/D_j)^a$. Ordinary multiplication in this
quotient keeps exactly the requested bidegree, because no factor has a
negative external degree ([Projection.lean](Projection.lean), `shift_dot`,
`reciprocal`). Each further layer in `denominators` raises the total
degree. There are finitely many layers. QED.

### ⟨1⟩4. Average the two null pairs in $d$ dimensions

**⟨2⟩1.** Expand an invariant tensor with external slots
$E^a F^a k^b l^b$ in delta matchings, where $0\le a,b\le2$. Equal
external labels can be permuted. A coefficient depends only on the
multiset of endpoint label pairs, since matching equal-coloured edges
induces just such a permutation. At rank eight this leaves 17 unknowns
among 105 matchings. The scalar term has coefficient 1.

**⟨2⟩2.** Select an edge $ij$ in each shape $t$ and contract those slots.
Matching them together contributes $d C_t$. A different preimage cuts
one remaining edge in either orientation, attaching its ends to $i,j$.
The two former neighbours of $i,j$ recover that directed edge uniquely
(`remove_loop`, `remove_edge`, `restore_edge`). Thus

$$
 d C_t+\sum_{\text{directed residual edges}} C_{\text{rejoined shape}}
 = (v_i\cdot v_j) C_{t\setminus ij}.
$$

The right side is zero unless the deleted labels form a dual pair.
Count repeated edges with multiplicity.

**⟨2⟩3.** There is one selected equation per shape. The matrix is
$dI+C$ with constant $C$. Clear denominators in any two solutions.
Comparing the top degree plus one and descending proves uniqueness
(`trace_unique`). Leading principal minors are monic, so rational
elimination has nonzero pivots (`eliminate`). [project.py](project.py)
checks every possible edge equation after solving. Use the resulting
coefficient once per **individual** delta matching and contract with
the actual loop momenta. This proof uses invariant tensor decomposition
at large integral dimensions before continuation. Setting $d=4$ on
a divergent graph would discard evanescent contributions.

**⟨2⟩4.** Write $A,B,C,H=D_0,D_1,D_2,D_3$ and $U=q^2,V=r^2$.
For neighbouring corners
$2(1+P_i\cdot P_j)=D_i+D_j-(P_i-P_j)^2$. For opposite corners replace
the first two terms by the other two corners and subtract $U+V$
(`scalar_dots`). For ordinary dots also subtract 2. At most six
dots remain since eight electron slashes and four soft powers supply
at most twelve loop vectors. Each expansion decreases this count by
one and combines signed powers before the next step. QED.

### ⟨1⟩5. Compare integrals and units

**⟨2⟩1.** Use $d^dp/\pi^{d/2}$ per loop. For $h=d/2$ the tadpole is
$\Gamma(a-h)/\Gamma(a)$. Integrate the sunset $A^{-a}B^{-b}U^{-u}$
by Schwinger parameters $s,t,w$. The Gaussian denominator is
$[st+w(s+t)]^h$. Substitute $w=st\,v/(s+t)$, then $s+t$ and
$s/(s+t)$. The beta, gamma and beta integrals give

$$
\frac{\Gamma(h-u)\Gamma(a+b+u-2h)
      \Gamma(a+u-h)\Gamma(b+u-h)}
     {\Gamma(h)\Gamma(a)\Gamma(b)\Gamma(a+b+2u-2h)} .
$$

Continue to signed $u$. A missing massive denominator gives a scaleless
integral. Divide by $\Gamma(3-h)$ per loop and cancel integer shifts
(`gamma_shifts`, `sunset`). At three loops send the signed scalar rows
to the [vacuum reducer](../masters/reduce.py).

**⟨2⟩2.** By ⟨1⟩2 the sign outside the trace is minus. Each loop adds
$(4\pi\mu^2/m^2)^\epsilon/(16\pi^2)$, each internal pair $4\pi^2 a$,
and the four waves $e^4$ with four powers of momentum giving the
expected inverse $m^4$. Strip the stated common factor and divide by
the 64 of ⟨1⟩1. This gives divisors $128,512,2048$ and one gamma per
loop (`units`). At three loops the coefficient of $b^4$ for
$4b^2=e^2F_+\cdot F_+/m^4$ has a $1/4$ from rooting on an internal
vertex. The labelled factor $64/16$ cancels it (`conversion`).
The adjacent and crossed comparisons therefore predict $2A,B$ in the
[raw master convention](../masters/z2.first.json).

**⟨2⟩3.** The one-loop sum gives $U=(1+\epsilon)/240$ exactly. The
two-loop sum gives $V=-1/(80\epsilon)-3/320+671\epsilon/25920+
O(\epsilon^2)$. These agree with [the lower-loop calculation](../twoloop/README.md).
At three loops all three constant-order master coefficients vanish
separately in each channel. [check.py](check.py) compares each quartic
master against ⟨2⟩2 over $\mathbb Q(d)$ and rejects the missing adjacent
factor. The actual scalar reduction is shared. These comparisons test
the numerator, diagram weights and external normalisation, conditional
on the listed analytic inputs. **QED.**
