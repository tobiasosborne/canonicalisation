# Crossed exchange in three fixed dimensions

For one bare ABAB contraction in the [series conventions](../series/README.md),
the calculation here uses only the half-dimensions
$2-\epsilon,3-\epsilon,4-\epsilon$, independent of photon number.
Both photon powers for a given half-dimension $2+k-\epsilon$ are between
1 and $k+1$. The phase of the electron loop is included. Each
pair of alternating derivatives removes one potential increase of the
scalar dimension after adding a photon boundary.
This gives a finite coefficient prescription for arbitrary $n\ge2$ under
the hypotheses below. A short recurrence in $n$ remains open.
The [three-coordinate version](simplex.md) integrates the overall scale
before expanding the mass factors.

Run `bash research/qed/exchange/check.sh` from the repository root.
The quick run checks three Lean files and the three-coordinate
calculation through sixteen photons. Add `--full` for the slower
four-coordinate comparison through twelve photons.
[bare.txt](bare.txt) lists the exact rows. Orders seven and eight are
predictions from this method. Use `--regenerate` for a fresh comparison
through the last row, allowing time for exact rational reduction.
In this directory `python3 -B exchange.py 4` prints rows $n=2,3,4$.
Each row gives $n$ and the raw coefficients of
$\epsilon^{-2},\epsilon^{-1},1,\zeta(3)$ in $[b^{2n}]X/\Gamma(1+\epsilon)^3$.
The factor $1/(128\,4^n)$, the adjacent contractions and mass matching
are separate. The sector is the local, 1PI, all-plus, single-circuit
spinor effective action with $d$-dimensional photons in Feynman gauge.

**Three-coordinate generator.** `bash research/qed/exchange/generate.sh {2..8}`
regenerates these rows with the projective polynomial algorithm and a
[scalar stream](../tables/README.md). Use Bash brace expansion or pass a
list of distinct orders between 2 and 50. Add `--split` to process
photon power differences separately. This route needs a C++17 compiler,
GMP with its C++ headers, and Python 3.10+. It calculates both poles and
the finite rational coefficient. The final column is read from the
[separate projection](../crossed/coefficients.csv), checking its two
channel weights. To avoid any cut-table input, pass `--independent`
to generate all columns from the scalar streams or `--zeta` to print
just the order and the computed $\zeta(3)$ multiplier. For example
`bash research/qed/exchange/generate.sh --independent {2..8}`
regenerates [bare.txt](bare.txt) using both streams.
The rows $n=2$ to $50$ are stored in [streamed.csv](../matching/streamed.csv)
with a [record of the run](../matching/streamed.md).
`bash research/qed/exchange/stream.sh` generates all 49 again and compares
every entry, in about 75 minutes. Name some orders to repeat only those.

## 1. Put the flux in one coefficient

**Assumptions.** Use the massive heat kernel, continued trace, Gaussian
measure and weak-field coefficient prescription of
[series §§1–2](../series/README.md). Assume dimensional regularisation
by meromorphic continuation, with integration of total derivatives and
coefficientwise changes of variables justified from convergent sectors
or auxiliary powers. Use the scalar identities and master inputs of
[series §§5–6](../series/README.md) and the true two-loop sunset through
order $\epsilon$ from [diagonal.py](../twoloop/diagonal.py). In particular
the scalar projection must pass its Laurent valuation checks. Nothing
requires summing a weak-field expansion at nonzero field.

**Claim.** With $t_i=\tanh(bs_i)/b$, write $(a,b',c,d')$ for the
four entries in order. The primes
distinguish them from field $b$ and dimension $d$.
Set $x=1/u$, $y=1/v$ for the photons $(02),(13)$. Define

$$
 A=\sum t_i,\quad B=(a+b')(c+d'),\quad L=(a+d')(b'+c),\quad
 C=\sum_i\prod_{j\ne i}t_j,\qquad E=ac-b'd',\qquad
 D=A+Bx+Ly+Cxy .
$$

Then the physical denominator at Wick rank $k$ is $(D+b^2 C)^{2+k}$
for physical pairs only. The zero-field determinant at times $t$ is
$U=uvD$. A spectator pair uses the uncharged determinant at $s$.

⟨1⟩1. Divide the physical graph polynomial by $uv\prod\cosh(bs_i)$.
Selecting neither photon gives $A+b^2 C$ by addition of hyperbolic
angles. Selecting just one gives $Bx$ or $Ly$. Selecting both gives
$Cxy$ by the four parallel segments. This also follows directly by
expanding the determinant in [kernel.py](../series/kernel.py).

⟨1⟩2. Each $ds_i$ cancels two inverse coshes from the Gaussian and
$du\,dv$ cancels $(uv)^{-2}$ upon inversion. A marked minor divided
by $uv$ has the same cosh factors except at its two endpoints.
Consequently its polynomial is obtained from the rooted minor by
putting $t_i$ on each unselected nonendpoint electron, $x,y$ on selected
photons and $qb$ on phase factors. Retain the sign, Wick half and spin
frequency of the route. This is `marks`.

⟨1⟩3. Put $r_i=bt_i$ and $S_i=s_i/t_i=\operatorname{atanh}(r_i)/r_i$.
Extract $e^{-A}$. The edge mass factor is $\exp[-t_i(S_i-1)]$.
The remaining spin factors for frequencies $0,\pm2$ are
$1,(1\pm r_i)/(1\mp r_i)$. A physical slash has frequency $\pm1$
and its missing cosh converts the exponential to $1\pm r_i$.
These are formal changes at $b=0$. In particular no extension of a
finite-field integration endpoint is asserted. QED.

## 2. Regulator matching

**Claim.** Use a surrogate for the spectator determinant and marked
covariances, with $W^0$ the zero-field minor before division by $uv$,

$$
 U(s)^\epsilon\mapsto U(t)^\epsilon\prod_i S_i^\epsilon,\qquad
 \frac{W^0_{ij}(s)}{U(s)}\mapsto
 \frac{W^0_{ij}(t)}{U(t)S_i S_j}.
$$

Keep the continued spin trace. If $T$ and $T_*$ are the true and
surrogate raw two-loop sunsets divided by $\Gamma(1+\epsilon)^2$, the
correction to the surrogate crossed result through finite order is
$-4[\epsilon](T-T_*)$, in its rational finite part alone.

⟨1⟩1. A sector in which a set $I$ of times shrinks has scale exponent
(including the measure, before $d\lambda/\lambda$)

$$
 |I|-(2+k)\nu_I(U)+\sum_{ij}\nu_I(W^0_{ij}).
$$

A valuation $\nu_I$ counts the minimum number of shrinking factors in
a monomial. Use the same lower bound for a charged minor, including its
phase monomials. The unmarked polynomial has positive coefficients.
Here are the only potentially marginal sets after including order
$2n\ge4$. For a triangle only its two hard slashes paired together
can contribute.

| Shrinking edges | Leading power | Count |
|---|---:|---:|
| Two consecutive electrons and their closing photon | 0 | 4 |
| All but one electron, including both photons | 0 | 4 |

* ⟨2⟩1. To reproduce the finite exhaustion, write $I$ as a nonempty
  subset of $0,1,2,3,u,v$. Each selected tree contributes
  $|I\setminus\mathrm{tree}|$ to the minimisation for $U$.
  For a marked tree also delete the two endpoints from that difference.
  The ten partial matchings and 63 subsets suffice. `test_faces` runs
  this check on the rooted minors. [Faces.lean](Faces.lean) repeats it
  in the Lean kernel, taking the following support formulas as input. For
  complementary electron times $r,s$ and closing photon $u$, the
  adjacent-pair minor at zero field has support
  $\{uv,rv,sv,rs\}$. The opposite-pair support is $\{uv,rs\}$.
  A nonconstant phase term has support $uv$ times $r,s$ or $rs$.
  Hence with 0 or 1 now denoting the order of each time, the bounds
  are $\min(u+v,v+\min(r,s),r+s)$, $\min(u+v,r+s)$ and
  $u+v+\min(r,s)$ respectively. The determinant support comes from
  $uvD$ in §1. `test_face_model` compares these minima with the
  rooted-minor inputs for every mask. Sets containing all electrons gain
  $2n$ powers. For example $C/D$ gains at least two such powers by
  $D\ge A$. An explicit power of $b$ in a minor always brings an
  additional unselected electron time when all four electrons shrink.
  The theorem `Exchange.Faces.all_faces` checks nonnegativity with
  this gain, the allowed equality cases for each matching, strict
  improvement on replacing any leading mark by a phase term, and
  positive orders of $uvE/U$ and $uvC/U$ on each marginal face.
  When five edges shrink it also checks $\nu_I(U)=2$ and
  $\nu_I(W^0_{ij})+1_{i\in I}+1_{j\in I}=3$.
* ⟨2⟩2. On ordered sectors nested sets of shrinking times give the
  successive ratios. The leading monomial of $U$ attains the minima
  for all these sets simultaneously by growing a spanning forest in
  order of increasing times. All remaining monomials have nonnegative
  residual powers. This gives the sector power bounds also at
  intersections. At large photon times use $x,y$ near zero.
  The polynomial $D$ contains $A$ and $Bx,Ly,Cxy$ with positive
  coefficients. A large photon may be held at inverse time zero
  for the denominator bound, since terms containing its inverse time
  are bounded relative to the remaining terms on bounded electron
  times. At large electron times the mass exponential dominates.
  Only a triangle inside a five-edge set can give a double pole.

⟨1⟩2. In a five-edge set with long electron $i$, the leading determinant
is linear in $t_i$. The same holds for any internal marked minor
contributing at leading power. A mark meeting $i$ is independent of
$t_i$. Thus replacement by $s_i$ multiplies the determinant and each
internal minor by $S_i$ and leaves a mark meeting $i$ unchanged.
All other $S_j$ tend to 1. The surrogate has exactly these ratios
(`self_energy` in [Exchange.lean](Exchange.lean)). All explicit phase
terms are suppressed here and at a marginal triangle, as is $C/D$.
For example at the triangle $a,b',u\to0$ the leading minors for
$(01),(23)$ are $-[cd'+(c+d')v]$ and $-v(a+b'+u)$.
At the five-edge set leaving $d'$ the leading internal minor for
$(01)$ is $-d'(c+v)$ and the minor meeting the long edge has degree
two in small times. The opposite internal minor $(02)$ starts at
$d'b'$. The other cases follow by relabelling or the same minors.
A difference with positive power in the five-edge variable has no
parent pole even if a nested triangle is marginal.

⟨1⟩3. At a triangle $a,b',u\to0$ let $w=a+b'+u$. The leading determinant
is $w[cd'+(c+d')v]$. The hard Wick covariance is $-1/(2w)$ times
the full metric. Contracting the hard slash and photon labels twice
gives $(2-d)^2$ from $\gamma_\mu\gamma_\nu\gamma_\mu=(2-d)\gamma_\nu$.
The remaining determinant, minor and trace give exactly a sunset.
The triangle integral can be extended with cutoff $\exp(-a-b')$,

$$
 \frac{1}{\Gamma(1+\epsilon)}
 \int_+ da\,db'\,du\;e^{-a-b'} w^{-3+\epsilon}
 =\frac{1}{(2-\epsilon)\epsilon}.
$$

First integrate $u$, then $a+b'$ and the unit ratio. Altering the
extension by a power-suppressed term has no effect on a residue.

⟨1⟩4. The difference $T-T_*$ vanishes pointwise at $\epsilon=0$.
Its two possible endpoint residues agree identically in $\epsilon$ by
the same long-edge argument as ⟨1⟩2. Hence this difference is
$O(\epsilon)$ after integration. The crossed difference also vanishes
pointwise there, so only triangle residues survive. No two triangles
can occur in a nested chain. By ⟨1⟩2 the parent limit has already
cancelled, so the four contributions add with no product or additional
parent residue. Each residue is
$-(d-2)^2(T-T_*)/[2(2-\epsilon)\epsilon]$ through finite order.
The cleared coefficient identity is `triangle_residue`. At four photons
$[\epsilon](T-T_*)=-422/405$, a finite correction of $1688/405$.
QED.

⟨1⟩5. For implementation, multiply each edge of §1 by $S_i^{\epsilon-\sigma_i}$
where $\sigma_i$ flags a spectator slash. Use the falling factorial
of $-2\epsilon$ for distinct spectator labels. Keep through order
$\epsilon^2$ on one charged edge, through $\epsilon$ on two consecutive
charged edges, and degree zero elsewhere. These are precisely the
supports that can meet the poles of ⟨1⟩1. Here support counts the
positive field orders of individual edges before multiplying by
marked minors. Explicitly charged minors and positive flux powers are
integrable without spectator corrections. For the surrogate sunset keep
through $\epsilon^2$ everywhere because its order $\epsilon$ is needed.
`lower` applies the elementary sunset formula, and `batch` checks both
lower Laurent cancellations with the true result before matching.

## 3. Remove every extra phase dimension

**Claim.** Let $h=2+k$ and $\sigma_i=(-1)^i$. Write

$$
 \delta=\sum_i\sigma_i t_i^2\partial_{t_i},\quad
 \phi=\sum_i\sigma_i t_i,\quad \psi=\sum_i\sigma_i t_i^2.
$$

At positive times the following identity lowers the denominator power,

$$
 2H(2H-1) C D^{-H-1}
  = 4\partial_x\partial_y D^{-H} - (\delta+H\phi)^2 D^{-H}.
$$

⟨1⟩1. Direct expansion gives $BL-AC=E^2$ and
$D_xD_y=CD+E^2$. The alternating derivative satisfies
$\delta D=\phi D-2E$, $\delta E=\phi E+C$, $\delta C=\phi C$.
These polynomial statements are `photon`, `linear_flow`, `nonlinear_flow`.

⟨1⟩2. Apply $\delta+H\phi$ once to get $2H E D^{-H-1}$.
A second application gives $2H C D^{-H-1}+4H(H+1)E^2D^{-H-2}$.
The mixed photon derivative is
$H^2 C D^{-H-1}+H(H+1) E^2 D^{-H-2}$. Subtraction proves the claim
(`phase` and `conjugate`). QED.

**Integrated recurrence.** At phase degree $j>0$, set $H=h+j-1$.
Let $P$ multiply $x^p y^q C^j D^{-h-j}$ and the measure
$e^{-A}U^\epsilon$. Always $0\le p,q\le k$.

⟨1⟩1. Multiply the identity by $C^{j-1}$, using ⟨1⟩1 above to move that
power inside with operator $\delta+h\phi$. Integrate by parts twice.
The divergence is $2\phi$, and $\delta\log U=\phi-2E/D$. Thus the
transferred first-order operator on $P$ is
$J+2\epsilon E/D$, where

$$
 J=(k-\epsilon)\phi-\delta+\psi.
$$

Writing $R=E/D$ gives $\delta R=C/D+2R^2$. By `adjoint_defect` the
difference between the squared transfer and $J^2$ has an explicit
$\epsilon$ and a factor $R$ or $C/D$. Both factors vanish on *each*
marginal face of §2. Therefore the difference vanishes through finite
order, also in nested limits. The mixed derivative itself has these
suppressions by §3 ⟨1⟩2, so evaluate its integral at $\epsilon=0$.
Only the final $j=1$ transfer into the bulk requires the regulator
in $J$. Dropping it there is unjustified.

⟨1⟩2. Integrate the mixed derivative against $x^p y^q$. When both
powers are positive the result is $pq$ times the same bulk integral
with powers $p-1,q-1$ and phase degree $j-1$. Otherwise write $m=p+q$.
Two lower endpoints with $m=0$ give $A^{-H}$. With $p=m>0$, the
$y=0$ endpoint followed by integration in $x$ gives

$$
 m!\,\frac{\Gamma(H-m)}{\Gamma(H)} A^{m-H} B^{-m}.
$$

For $q=m>0$ use $L$ in place of $B$. Infinity terms vanish by $H>m$.
These formulas include $m=0$. Expand the remaining $C^{j-1}$ by
its four monomials. For electron powers $(i,l,o,r)$ set
$s=i+l+2,t=o+r+2$, after rotating for $L$. Integrating the two
within-pair ratios, the ratio of pair sums, then $A$ supplies

$$
 \mathrm B(i+1,l+1)\,\mathrm B(o+1,r+1)\,
 \mathrm B(s-m,t-m)\,\Gamma(s+t-H-m).
$$

This is `contact`. It includes a real boundary contribution even with
two unraised photon powers.

⟨1⟩3. The binomial phase coefficient is
$w_j=(-1)^j\binom{h+j-1}j$. Use $jw_j=-H w_{j-1}$ with ⟨1⟩1–2.
For a descending Horner sweep add the source of order $2(n-j)$ and
pass $J^2 P$ minus four times the bulk mixed derivative to the next
row, divided by $2j(2h+2j-3)$. For endpoint terms accumulate their
integrals directly with weight $-4w_{j-1}/[2j(2h+2j-3)]$.
`transfer` and `horner_exact` verify the scaling and induction given
the local integral identities. Dihedral symmetry acts on marked powers
together with times. A one-step rotation changes the sign of $J$,
so fold only after *two* applications. Simultaneous spin reversal
multiplies the edge coefficient by $(-1)^{2n-r}$ at explicit minor
degree $r$.

⟨1⟩4. At $j=0$ return to $u,v$. A term
$t^i x^p y^q D^{-h}U^\epsilon$ represents a scalar integral in dimension
$2h-2\epsilon$ with electron powers $i_l+1$ and photon powers
$k+1-p,k+1-q$, multiplied by $\prod_l i_l!\,(k-p)!\,(k-q)!$.
This proves the stated fixed bound (`bounded_photons`). Use the
[existing triangle and mixed-bubble reduction](../series/reduce.py)
and its Laurent checks, then restore the independent boundary and §2
correction. The finite jet multiplication is `evanescent`. QED.

## 4. Checks and limits

[checks.py](checks.py) compares both low momentum calculations and the
position-space inputs through $n=6$ in the full run. The latter share
the trace, minors, scalar reduction and master projection. The tests
also check the triangle and five-edge census, the symmetry fold,
a missing order, an altered finite term, an altered sunset and a dropped
photon boundary. The last mutation leaves both pole comparisons green.

[Exchange.lean](Exchange.lean), [Faces.lean](Faces.lean) and
[Simplex.lean](Simplex.lean) import
only Std. [simplex_checks.py](simplex_checks.py) exercises independent
moment projections, compares separated and combined photon families,
and mutates a finite rational term and a finite $\zeta(3)$ term separately.
The latter mutation adds 1 to the last rank-zero vertex seed at four
photons. The constant term after angular elimination then multiplies
the unit crossed integral, with zero rational projection and
$2\zeta(3)/\epsilon$ residue. The shift in the $\zeta(3)$ multiplier
is $-32\cdot 6\cdot 3\cdot 2=-1152$ with both poles unchanged.

The named theorems
establish algebra and the conditional fold. Sector continuation, integration
by parts, boundary estimates, spin trace and the Python implementation
are outside those proofs. No resource-exhausted or valuation-failing
run supplies a coefficient. The number of electron exponents still grows,
and the reference implementation stores many rational functions.

## 5. One hundred photons

The last row of [streamed.csv](../matching/streamed.csv) was computed once
more, rank by rank and with the $\zeta(3)$ channel from the scalar stream
instead of the cuts. [hundred.txt](hundred.txt) is the result, in the same
five-column format as [bare.txt](bare.txt) at $n=50$.
[hundred.parts](hundred.parts) gives the three rational Laurent
projections in order of Wick rank. Each line
starts with $n,k,-1$ where $-1$ selects all photon power differences.
Then come the coefficients from $\epsilon^{-3}$ through $\epsilon^0$,
including the photon boundaries. The last line is the signed sunset
correction of §2. To reproduce this result directly from the two
scalar streams use `bash research/qed/exchange/check.sh --hundred`.
This includes the quick checks, then computes each rank, compares the
rational records and correction separately and verifies the total
row. The three ranks run as separate processes. On the machine of the
[run record](../matching/streamed.md) this took 5 minutes 41 seconds, with
2.5 GB for the largest process. The quick checks alone reassemble those records using the separate
[period table](../crossed/coefficients.csv). They also reject a sign
change in the correction and a missing rank. See
[the scalar valuation argument](simplex.md#5-why-two-scalar-channels-suffice)
for the hypotheses on this extraction.

**Pole check.** Assume the on-shell insertions and cancellation of poles
from [series §7](../series/README.md). Neither pole prediction below uses
the crossed row as an input.

⟨1⟩1. Write $p=4-4n$, $C_1=u_0+u_1\epsilon+\cdots$ and
$C_2=v/\epsilon+w+\cdots$. The two poles of
$p_1 z_2+p_1(p_1-1)z_1^2/2$ have coefficients
$D=9p^2/32$ and
$S=45p/64-18/32+3p(p-1)/4-9(2p-1)/16$
by Laurent multiplication (`insertion` in [Simplex.lean](Simplex.lean)).
The other insertion $p_2 z_1 C_2$ gives $-3pv/4$ and
$-3pw/4+(3-p)v$ (`double_insertion`).

⟨1⟩2. Subtract the insertions, restore the normalisation and remove
both adjacent pairings. Thus the raw crossed poles are

$$
 -128\,4^n\left(-3pv/4+D u_0,\;
 -3pw/4+(3-p)v+S u_0+D u_1\right)-2(A_{-2},A_{-1}).
$$

[hundred.py](hundred.py) uses the [two lower loops](../twoloop/diagonal.py)
and [adjacent graph](../adjacent/bare.txt) for this comparison at
every row of [streamed.csv](../matching/streamed.csv), $n=2$ to $50$.
Both poles agree. This checks no finite component. For that see the
[integral in four dimensions](../crossed/bulk/README.md). QED.
