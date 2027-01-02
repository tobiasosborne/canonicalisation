# A labelled four-photon benchmark

Start from the ordinary free electron propagator with one momentum shift
at each vertex. For the leading all-plus amplitude, the **420 adjacent
words give twice the AABB integral and the 210 crossed words give the
ABAB integral once**. Each statement holds on every master coefficient
as a rational function of $d$, before Laurent expansion. No background
propagator, phase or field-dependent kernel enters the construction.

Changing two external polarisations gives a separate **++−−** sum.
Together the projections determine [both local quartic operators](#a-second-local-operator-from-mixed-helicities).
Their one- and two-loop values recover the known independent corrections.
A [third, non-forward state](#a-third-projection-at-right-angles) then
measures a predicted combination of the same two numbers. So does a
[constant magnetic field](#a-check-without-labelled-diagrams), which uses
no labelled diagrams.

The 630 words here come from [diagrams.py](diagrams.py) alone. On the
`main` branch an optional check in `bridge/qed` at the top of the repository
matches them one by one with the diagrams listed by the Rust library. It
evaluates this integrand on the library's 61 and 117 representatives
and recovers the stored claims. That directory is absent from the research
branch, and nothing here needs it.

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

The first command checks the four Lean modules, the full word inventory,
literal lower-loop sums and mass matching against saved three-loop claims.
The second recomputes both helicity projections, then the right-angle one
(three to five minutes on its own, in up to four processes of 450 MB). It writes the scalar inputs
`z2.json`, `mixed.json` and `normal.json`, their `.first.json` reduction
claims and `lower.json` to a **new** directory. Omit `--emit` for the same
checks without writing. Each input contains the full sum, including all
multiplicities. The last command builds
the [Lean IBP checker](../ibpcert/Main.lean) in a temporary directory,
generates common scales and replays all six lists. Add `--normal` to
replay only the right-angle pair. A failed or interrupted
run establishes no claim. To check the mixed finite part with different pivots, gamma ratios and
Laurent arithmetic run

```bash
nice -n 12 python3 -B ../masters/replay.py /tmp/labelled-output/mixed.json inputs/mixed.first.json
```

The same command with `normal` in place of `mixed` checks the third
projection. To rerun only that calculation use
`python3 -B right_angle.py --emit DIR`.

The generated inputs are completely specified by [check.py](check.py), [diagrams.py](diagrams.py), [project.py](project.py) and [right_angle.py](right_angle.py).

| Three-loop channel | Words | Orbits of size 2, 4, 8, 16 | Taylor terms | Constant rows | Quartic rows | Quartic square orbits |
|---|---:|---|---:|---:|---:|---:|
| AABB | 420 | 0, 7, 15, 17 | 255,088 | 390 | 3,589 | 1,828 |
| ABAB | 210 | 1, 4, 10, 7 | 620,138 | 618 | 11,550 | 2,240 |

Count each nonzero representative monomial once after the numerator and
denominator series are multiplied, with orders zero and four retained.
A scalar row combines all contributions with the same six signed powers.
The square acts only on these final powers. The orbit reduction
saves 569 of 630 symbolic traces in the all-plus calculation. The [background calculation](../background/README.md)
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

## A second local operator from mixed helicities

Let $X=F_{\mu\nu}F^{\mu\nu}$ and $Y=F_{\mu\nu}\widetilde F^{\mu\nu}$
in Minkowski signature. In the same single-electron-loop sector, with
the pole mass and Thomson charge, write

$$
\mathcal L_4 = \frac{e^4}{\pi^2m^4}
 \sum_{j=0}^2 a^j \left(\mathcal A_j X^2+\mathcal B_j Y^2\right)+O(a^3).
$$

Write $Z=\zeta(3)$, $P=\pi^2$, $H=\pi^2\log 2$. The results of the two
physical projections are

| Loops | $\mathcal A_j$ | $\mathcal B_j$ |
|---|---|---|
| 1 | $1/1440$ | $7/5760$ |
| 2 | $(1/1440)(40/9)$ | $(7/5760)(1315/252)$ |
| 3 | $286213/2211840-452303 Z/4423680+P/1152-H/720$ | $1164733/8847360-1708583 Z/17694720+7P/4608-7H/2880$ |

These are conditional research results. The exact all-plus comparison,
lower-loop controls and mixed pole cancellations test different parts of
the calculation. The [right-angle projection](#a-third-projection-at-right-angles)
tests the mixed sum including its finite term, with the same diagram list,
trace recursion and reduction. The [magnetic field](#a-check-without-labelled-diagrams)
gives the mixed bare numerator without the first two.

### ⟨1⟩6. Separate the two invariant couplings

**Assume** the same physical hypotheses as above, locality of the
leading quartic, parity and the four-dimensional decomposition into
$X^2,Y^2$ after restricting the external states. For instance, for a
constant field the two skew blocks give a symmetric quadratic in their
squares as in [the two-plane derivation](../twoloop/README.md).
Use the [forest reduction](../forests/README.md) and
[on-shell input](../matching/README.md) there for mass matching.
The helicity projection is made with the external states kept in four
dimensions even when the internal regulator differs from four.

**Claim.** With these hypotheses the table follows from the raw labelled
inputs in [inputs](inputs) and the mass and integral conventions above.
[Quartic.lean](Quartic.lean) checks the conditional matching algebra.

**⟨2⟩1.** Keep the momenta of ⟨1⟩1 and change the polarisations to
$(E,F,F,E)$. The last two wedges now lie in the opposite Hodge
eigenspace. The only surviving matching is $(01)(23)$ and contributes
$8(-2xy)^2=32x^2y^2$. The product of Hodge eigenvalues is
$(-i)(+i)=+1$, so $Y^2$ has the **same** labelled coefficient as
$X^2$. In contrast the all-plus product is $-1$ (`mixed_frame`).
This forward point has nonzero projections on two linearly independent
rows. No division by a vanishing transfer invariant occurs.

**⟨2⟩2.** Denote the two stripped on-shell coefficients by $D_+,D_m$ at
the chosen loop order. By ⟨1⟩1, ⟨1⟩5 and ⟨2⟩1,
$D_+=-8(\mathcal A_j-\mathcal B_j)$,
$D_m=-8(\mathcal A_j+\mathcal B_j)$.
Consequently (`two_invariants`)

$$
\mathcal A_j=-(D_++D_m)/16,\qquad
\mathcal B_j=(D_+-D_m)/16 .
$$

The 64 in the all-plus divisors becomes 32. Hence the bare ++−− sums
are divided by $64,256,1024$ respectively besides the gamma factors
(`mixed_units`).

**⟨2⟩3.** In ⟨1⟩2 restrict label permutations to ones preserving the
partition $(03)(12)$, allowing a simultaneous $E,F$ swap. Besides the
identity these are $(01)(23),(02)(13),(03)(12)$. They preserve $xy$,
so there is no odd cancellation argument by reversal of one beam.
Calculate all three bidegrees directly. Both lower orders vanish
separately on each of the three masters in both chord patterns.
For one and two loops all literal sums agree with their 3 and 15
representatives through order four. The ordinary trace test uses the
changed polarisations too.

| Mixed channel | Words | Orbits of size 2, 4, 8 | Taylor terms | Rows of orders 0, 2, 4 | Corresponding square orbits |
|---|---:|---|---:|---|---|
| AABB | 420 | 12, 27, 36 | 521,418 | 390, 1,330, 3,589 | 243, 715, 1,828 |
| ABAB | 210 | 9, 18, 15 | 1,193,396 | 618, 3,265, 11,550 | 255, 781, 2,240 |

Thus 117 traces stand for the 630 directed diagrams, saving 513
evaluations. The compiled quartic replays have the same counts and scale
degrees as all-plus, with different scalar coefficients.

**⟨2⟩4.** Use the [separate lower-loop inputs](inputs/lower.json),
with numerator and denominator coefficients in ascending powers of $d$.
The mixed results after ⟨2⟩2 are

$$
U_m=-\frac{11}{720}(1+\epsilon),\qquad
V_m=\frac{11}{240\epsilon}+\frac{1411}{25920}
    -\frac{721}{77760}\epsilon+O(\epsilon^2).
$$

Let $p=-4-2\epsilon$, $q=-4-4\epsilon$ be the mass powers at fixed $eF$
and fixed scales. Write $m_0/m=1+aR u+a^2R^2 v+\cdots$ with

$$
 u=-\frac{3}{4\epsilon}-\frac1{1-2\epsilon},\qquad
 v=\frac9{32\epsilon^2}+\frac{45}{64\epsilon}+\frac{199}{128}
       -\frac34 Z-\frac5{16}P+\frac12 H+O(\epsilon).
$$

Then $V_m+p u U_m$ is regular with limit $-391/5184$. With the
all-plus value $5/192$, ⟨2⟩2 gives the two known shifts shown in the
table (`lower_controls`). This check uses the two separate bare sums.

**⟨2⟩5.** The three-loop [mixed master claim](inputs/mixed.first.json)
gives the following directed sums after removing $\Gamma(1+\epsilon)^3$.

| Channel | $\epsilon^{-2}$ | $\epsilon^{-1}$ | Finite |
|---|---:|---:|---|
| AABB | $-1232/15$ | $-61988/405$ | $-254186/135+40960 Z/27$ |
| ABAB | $176/15$ | $-4552/405$ | $-4421/24+342371 Z/2160$ |

Their sum divided by 1024 is $W_m$. By the fixed-field Taylor rule in
[Matching.lean](../matching/Matching.lean) (`insertions`, `truncation`)
the mass term is $C_m=q u V_m+[p v+p(p-1)u^2/2]U_m$. Substitution gives
(`mixed_bare`, `mixed_ct`)

$$
\begin{aligned}
W_m &= -\frac{11}{160\epsilon^2}-\frac{1109}{6912\epsilon}
       -\frac{2232433}{1105920}+\frac{3619171}{2211840}Z+O(\epsilon),\\
C_m &=  \frac{11}{160\epsilon^2}+\frac{1109}{6912\epsilon}
       -\frac{2411}{34560}-\frac{11}{576}P-\frac{11}{240}Z+\frac{11}{360}H
       +O(\epsilon).
\end{aligned}
$$

The common $R^3$ tends to one after both poles cancel. The result is

$$
D_m=-\frac{461917}{221184}+\frac{703559}{442368}Z
     -\frac{11}{576}P+\frac{11}{360}H.
$$

Combine with the [all-plus inputs](inputs/z2.first.json) by ⟨2⟩2 to
obtain the three-loop row (`mixed_matching`, `invariant_values`).
[quartic.py](quartic.py) carries out the rational mass algebra before
taking Laurent coefficients and checks the period coefficients
separately. A fast replay with `python3 -B quartic.py` uses saved
inputs. The complete run replaces them by fresh calculations first.
**QED.**

## A third projection at right angles

Two numbers per chord pattern and master describe the local quartic. Two
probes measure them, so a third probe is a test. Take four **identical
linear polarisations**, normal to the plane of a 90° scattering. The
momenta are no longer opposite in pairs, and the labelled sum $N$ must
satisfy

$$
 \boxed{\;N=\tfrac32\,P+3M\;}
$$

where $P,M$ are the all-plus and mixed sums above. [right_angle.py](right_angle.py)
computes $N$ from the 630 diagrams. The equation holds on each of $T,M,N$
in each chord pattern, exactly in $\mathbb Q(d)$. The same equation holds
for the full regulated sums at one and two loops.

### ⟨1⟩7. Predict the right-angle sum

**Assume** the hypotheses of ⟨1⟩6, for each chord pattern separately. The
complete placements of the external photons on a fixed pattern of internal
chords satisfy the Ward identity of ⟨1⟩1⟨2⟩3, so gauge invariance does
not mix AABB with ABAB.

**Claim.** For each pattern $N=\frac32P+3M$ as regulated integrals. The
coefficients follow from the external states alone.

**⟨2⟩1. The state.** In components $(x,y,z,x^4)$ take

$$
k_0=(0,0,1,i),\quad k_1=(1,0,0,-i),\quad k_2=(-1,0,0,-i),\quad
k_3=(0,0,-1,i),\qquad \epsilon_j=(0,1,0,0).
$$

They are null, sum to zero and are orthogonal to $\epsilon$. Under
$x^0=-ix^4$ legs 0 and 3 enter along $\pm z$ and legs 1 and 2 leave along
$\pm x$. The products are $k_0\cdot k_3=k_1\cdot k_2=-2$, and $1$ for
the other four pairs (`normal_frame`).

**⟨2⟩2. Only one invariant contributes.** For $F_i=ik_i\wedge\epsilon$,

$$
F_i\cdot F_j=-2\,k_i\cdot k_j,\qquad
F_i\cdot\widetilde F_j=-2\,\varepsilon_{abcd}\,k_i^a\epsilon^b k_j^c\epsilon^d=0,
$$

since $\epsilon$ occurs twice in the second (`normal_contraction`). Thus
$Y^2$ drops out.

**⟨2⟩3. Count the matchings.** As in ⟨1⟩1 each unordered matching occurs
eight times in the coefficient of $\prod t_i$ in $[(\sum t_iF_i)^2]^2$.
After $k_i\to tk_i$ the three matchings give (`normal_factor`)

$$
8\left[(4t^2)^2+(-2t^2)^2+(-2t^2)^2\right]=192\,t^4 .
$$

**⟨2⟩4. Eliminate the couplings.** Let $\alpha,\beta$ multiply $X^2,Y^2$
in the common units of the labelled sums. By ⟨1⟩1, ⟨1⟩6 and ⟨2⟩3

$$
P=64(\alpha-\beta),\qquad M=32(\alpha+\beta),\qquad N=192\,\alpha .
$$

Hence $2N=3P+6M$ (`normal_prediction`). Any two of the sums determine both
couplings (`two_probes`). The equation is necessary and sufficient for a
solution of all three to exist (`third_probe`).
[probes.py](probes.py) computes the three rows from the momenta and
polarisations and forms the equation from them. No coefficient is
entered by hand. QED.

**⟨2⟩5. From integrals to masters.** ⟨2⟩4 is an identity of meromorphic
functions of $d$. The script checks it on each coefficient of $T,M,N$
in $\mathbb Q(d)$. That is the same statement if the three masters are
linearly independent over $\mathbb Q(d)$, which is assumed in the usual
way, and a stronger one otherwise. The equality of coefficients is an
exact observation in either case.

### ⟨1⟩8. Compute the sum itself

**⟨2⟩1. One Taylor variable.** Momentum conservation now involves all
four legs. Scale them together. Every prefix of external momenta has a
nonzero norm in general, so an electron line with prefix $S$ carries

$$
D_p+2t\,P_p\cdot S+t^2S^2 .
$$

Work modulo $t^5$. Put $u=-(2tP_p\cdot S+t^2S^2)/D_p$. Then the inverse
is $D_p^{-1}(1+u+u^2+u^3+u^4)$ (`normal_reciprocal`). Forward momenta
instead allowed two independent variables.

**⟨2⟩2. Symmetry.** A permutation of the legs preserves the products
$k_i\cdot k_j$ when it preserves the partition $(03)(12)$. This is the group of the mixed
projection (`frame_transport`), so the 117 representatives and weights
of ⟨1⟩6⟨2⟩3 apply. The larger all-plus group gives a wrong one-loop
value, which the script checks.

**⟨2⟩3. Average in $d$ dimensions.** At most four slots carry
$\epsilon$ and four carry partial sums of momenta. The average is an
invariant tensor, linear in each external slot. Expand the momentum slots
over pairs. A pair contributes $S_i\cdot S_j$ times the average in which
both slots carry one unit vector, orthogonal to $\epsilon$ and to the
vectors of the other pairs (`normal_axis`, `normal_axes`). Mixed pairs
vanish since $\epsilon\cdot k_i=0$. The same trace recursion as in
⟨1⟩4 supplies these averages, now with orthonormal colours.

**⟨2⟩4. Checks.** The trace of every representative is compared with the
ordinary Clifford product at $d=6$. One contracted leg is compared with
the difference of shifted and unshifted electron loops at fixed loop
momentum, where that difference is nonzero. This covers one word with no
internal photon, one with a single photon and both patterns with two
(`inverse_difference`, `boundary`). At one and two loops all 6 and 60 words are summed literally.
At three loops both lower orders vanish on every master. QED.

| Right-angle channel | Taylor terms | Rows of orders 0, 2, 4 |
|---|---:|---|
| AABB | 3,361,360 | 390, 1,122, 3,589 |
| ABAB | 6,417,827 | 618, 2,433, 11,550 |

The claim is [normal.first.json](inputs/normal.first.json) and the digest
of its regenerated 1.6 MB input is [stored next to it](inputs/normal.first.sha256).
The compiled replay accepts both lists.

### What the three labelled projections share

| Ingredient | $P$ and $M$ | $N$ |
|---|---|---|
| External states, momentum products | forward, null pairs | non-forward, linear polarisation |
| Taylor expansion of traces and propagators | two variables | separate code, one variable |
| Contraction of the angular average | null pairs | separate code, unit axes |
| Word inventory and symmetry classes | shared | shared |
| Clifford trace recursion, loop routing | shared | shared |
| Solver for invariant tensors | shared | shared |
| Scalar reduction and master values | shared | shared |

So $N$ tests the kinematic part of the mixed calculation, and the
locality and gauge invariance of each pattern. It cannot see an error that
multiplies all three sums of a pattern by one factor (`common_factor`).
An incorrect diagram weight or trace normalisation would be of this kind.
The next section fixes these factors.

## A check without labelled diagrams

Put the electron in a constant field and let only the two internal photons
be quantised. Let $R_4,R_2$ be the bare coefficients of $b^4$, $b=ef/m^2$, for
one pairing in the [self-dual field](../background/README.md) of rank four
and in a [magnetic field](../background/README.md#a-magnetic-field-of-rank-two)
of rank two. Let $w=2,1$ for AABB, ABAB. Then

$$
 \boxed{\;w\,R_4=P,\qquad 8w\,R_2=P+2M\;}
$$

on each of $T,M,N$ in $\mathbb Q(d)$. The first equation is the all-plus
comparison of ⟨1⟩5. The second determines the mixed sum $M$.

### ⟨1⟩9. Predict the mixed sum from two constant fields

**Assume** the hypotheses of ⟨1⟩6, those of the
[background derivation](../background/README.md#derivation), and that the local
quartic per chord pattern is the same functional for plane waves at low
energy and for a constant field. Each pattern includes all placements of
the external photons, so it is gauge invariant as in ⟨1⟩7.

**⟨2⟩1. Invariants.** Let the quartic of the labelled sums be
$\alpha X^2+\beta Y^2$. For $F_{12}=f,F_{34}=g$ one has
$X=2(f^2+g^2)$ and the Euclidean $Y=4fg$, whose square changes sign on
continuation. The self-dual field $g=f$ gives $16(\alpha-\beta)f^4$ and the
magnetic field $g=0$ gives $4\alpha f^4$ (`constant_fields`).

**⟨2⟩2. Weights.** The background words are rooted at one of the four
internal photon vertices, which puts a factor $1/4$ in front of their sum
(⟨1⟩5⟨2⟩2, `conversion`). Four endpoints on a circle have two
adjacent matchings, equal under a cyclic shift, and one crossed
matching. The labelled sum of a channel contains all of them, $R$ only
one. Therefore $wR/4$ equals the quartic at $f=1$, so
$wR_4=64(\alpha-\beta)$ and $wR_2=16\alpha$.

**⟨2⟩3. Eliminate.** With $P=64(\alpha-\beta)$ and $M=32(\alpha+\beta)$ from
⟨1⟩6, $P+2M=128\,\alpha=8wR_2$ (`rank_prediction`). Likewise $N=12\,wR_2$.
Conversely the two fields alone determine $M$ and $N$
(`background_probes`). QED.

**⟨2⟩4. Comparison.** [probes.py](probes.py) computes the rows
$(64,-64)$ and $(16,0)$ from the field matrices and $w$ from the three
matchings. It then requires two couplings to explain all five
measurements, which is three independent equations per channel and master.
The claims are read from [masters](../masters/README.md). The script rejects
each of the following:

- a changed master coefficient, or the wrong sign in one channel
- the self-dual invariants for the magnetic field
- a missing factor from the root
- a spinor trace equal to the rank of the field
- $w=1$ for AABB, or exchanged weights
- one common factor on all three labelled sums

**⟨2⟩5. What is shared.** The background code has its own Clifford trace,
routing, tensor averages and expansion in the field. It imports nothing
from this directory and never lists a labelled word. Both routes use

- the [scalar reduction](../masters/README.md) to $T,M,N$, including its
  rational arithmetic and master values
- the physical assumptions above, the dimensional prescription
  $\operatorname{tr}1=4$ and the two chord patterns.

The two background fields share their generator with each other. The equality
of the labelled and background masters was found exactly and is not a
theorem about the Python programs.
