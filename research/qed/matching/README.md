# Putting the mass on shell

The coefficient of a field monomial scales as a known power of the
electron mass. This turns the insertion of every allowed mass counterterm
into a few products of short Laurent series. A pole cancellation checks
only two of their entries. A wrong finite mass shift can pass this test.

[Run the matching checks](check.sh) with `bash check.sh` from this
folder. [match.py](match.py) combines the stored bare results with fresh
one- and two-loop expansions. The [full replay](../check.sh) also rebuilds
the integrals. The [research overview](../README.md) defines the observable
and summarises where the two three-loop methods agree.

The [basis comparison](bridge.md) checks the regulated answer before
expanding in $\epsilon$. It compares all three master coefficients
at four, six and eight photons in Lean and in Python.
[sequence.csv](sequence.csv) holds all four coefficients at every even
photon number from 4 to 100.
The [general formula](periods.md) isolates the rational remainder
and explains why two geometric terms cancel at every order.

## Hypotheses and claim

Take the leading local term at $N=2n\ge4$, all outgoing positive
helicities, in four-dimensional massive spinor QED. Select the coefficient
linear in the number of identical electron species. Work at fixed $eF$
in dimensional regularisation with $d=4-2\epsilon$ loop momenta and
four physical external dimensions. Set

$$
z=\frac{e^2F_+\cdot F_+}{m^4}=4(ef/m^2)^2,\qquad
a=\frac{\alpha}{\pi},\qquad R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon).
$$

Take the physical pole mass and Thomson charge. Assume the
[marked-forest reduction](../forests/README.md#5-replace-the-forests-by-mass-derivatives)
under its stated regulator, Ward, routing and residue hypotheses. In
particular, local field and vertex renormalisations cancel on the closed
electron line. The charge correction to an internal photon would carry an
extra fermion loop. Vacuum and Maxwell subtractions have lower field
degree. Assume locality and transversality for the superficially
logarithmic four-photon graph, excluding an independent overall subtraction
there. The calculation does not address reducible photon propagation.

At loop $L$ remove $-m^4a^{L-1}R^L/(8\pi^2)$ and extract $[z^n]$.
Call the resulting **bare** coefficients $U,V,W$ at one, two and three
loops respectively. They use the displayed mass as the expansion point.
Let $m_0/m=1+aR u+a^2R^2 v+O(a^3)$, with $u,v$ evaluated at this same
point. No factor of $R$ is included in $u$ or $v$.

**Claim.** With $p_L=4-4n-2L\epsilon$, the on-shell, three-loop
coefficient in units $-m^4a^2/(8\pi^2)$ is the finite limit of

$$
R^3(W+C),\qquad
C=p_2uV+\left(p_1 v+\frac{p_1(p_1-1)}2u^2\right)U. \tag{1}
$$

The checks below require exact cancellation of all poles first.

## ⟨1⟩1. Expand at fixed background

**⟨2⟩1.** A monomial before stripping its prefactor is proportional to
$m^{4-4n-2L\epsilon}$. The three exponents come from engineering
dimension, the field variable and $R^L$, respectively. Holding $R$
constant during the derivative would lose finite terms.

**⟨2⟩2.** For $t=aR$, let $g=(1+ut+vt^2)^p$ through second order.
The first two coefficient equations of
$(1+ut+vt^2)g'=p(u+2vt)g$ with $g(0)=1$ give
$g_1=pu$ and $g_2=pv+p(p-1)u^2/2$.
[Matching.lean](Matching.lean) proves this implication in `power_coeffs`.
The falling power is essential since the second derivative is
$m^2\partial_m^2$, not $(m\partial_m)^2$.

**⟨2⟩3.** Multiply the three bare terms by their respective weights
from ⟨2⟩2. Only the second, first and zeroth corrections to $U,V,W$
contribute at $t^2$. This gives (1) by `insertions`. The term $p_2uV$
uses the **bare** sunset. Its subdivergence still needs the other terms
in (1).

## ⟨1⟩2. Fix the two-loop mass coefficient

**⟨2⟩1.** Keep zero extra closed loops. With
$P=\pi^2$, $Z=\zeta(3)$ and $H=\pi^2\log 2$, the inputs are

$$
u=-\frac{3}{4\epsilon}-\frac{1}{1-2\epsilon},\quad
v=\frac{9}{32\epsilon^2}+\frac{45}{64\epsilon}
 +\frac{199}{128}-\frac{3Z}{4}-\frac{5P}{16}+\frac{H}{2}+O(\epsilon).
$$

For $u$ see the [one-loop mass derivation](../twoloop/README.md).
For $v$ use the pure Abelian $C_F^2$ term in
[Melnikov and van Ritbergen, eqs. (39)–(40) and the following expansion](https://arxiv.org/pdf/hep-ph/0005131#page=10).
Their single-electron QED expression later in the paper includes an
additional closed-loop term. Using it here would change the sector.

**⟨2⟩2.** Independently recombine the master representation of
[Adkins, Mitchell and Turan, eqs. (86), (88), (A13)](https://arxiv.org/pdf/2610.26750#page=13)
at $N=0$ in **their** loop counter. Write $G=e^{\gamma_E\epsilon}\Gamma(1+\epsilon)$
and $D=\epsilon^2 M_{d2}/G^2$, $E=\epsilon^2 M_{e3}/G^2$.
Use $G^{-2}=1-P\epsilon^2/6+2Z\epsilon^3/3+P^2\epsilon^4/120
+O(\epsilon^5)$ from the [log gamma expansion](https://dlmf.nist.gov/5.7#E3).
Their beta product gives

$$
D=-\frac{1-4\epsilon}{(1-2\epsilon)(2-3\epsilon)(1-3\epsilon)}
 \left(1+\frac{2P}{3}\epsilon^2+8Z\epsilon^3+O(\epsilon^4)\right).
$$

Indeed the gamma ratio after extracting the rational factor is
$G(-\epsilon)^2G(-4\epsilon)G(2\epsilon)/
[G(-2\epsilon)G(-3\epsilon)G(\epsilon)]$, writing $G(x)=e^{\gamma_E x}\Gamma(1+x)$.
The master (A13) gives

$$
E=-\frac32-\frac{17}4\epsilon-\frac{59}8\epsilon^2
 -\left(\frac{4P}3+\frac{65}{16}\right)\epsilon^3
 +\left(-28Z+8H-\frac{26P}3+\frac{1117}{32}\right)\epsilon^4
 +O(\epsilon^5).
$$

**⟨2⟩3.** Multiply (86) by $32\epsilon^4(1-2\epsilon)^2/G^2$.
Substitute the two series and $\epsilon^2 M_a^2/G^2=(1-\epsilon)^{-2}$.
The numerator becomes
$3-9\epsilon+8\epsilon^4
-2\epsilon(1-2\epsilon)(1-\epsilon)(4-5\epsilon-6\epsilon^2+8\epsilon^3)D
+(1+\epsilon)(1-2\epsilon)^3(2+\epsilon-2\epsilon^2)E$.
Its constant and linear terms vanish. Dividing by the remaining unit
factor gives exactly the three coefficients in ⟨2⟩1.
[OnShell.lean](OnShell.lean) proves the two normalisations and the
unique recovery in `mass_reduction`. `scale_conversion` checks the
independent shortcut from (90). In particular $-17P/64$ in that scale
becomes $-5P/16$ here. The published master and gamma evaluations are
analytic inputs to the proof.

## ⟨1⟩3. Predict the poles without integrating at three loops

**⟨2⟩1.** Multiply (1) by $\epsilon^2$. All factors $U$, $\epsilon V$,
$\epsilon^2W$, $\epsilon u$, $\epsilon^2v$ are now regular if the
skeleton sum has no pole worse than second order. Check that premise
before applying the rule. For each regular series retain only powers
zero through two. The Cauchy product in this range uses exactly these
entries by `Window.take_mul`. The identity `truncation` proves that the
finite rule is insensitive to all higher terms. The $\epsilon^1$ term
of $V$ and $\epsilon^2$ term of $U$ are essential.

**⟨2⟩2.** Set $p=4-4n$ and let $D$ be the two-loop, on-shell finite
coefficient in the same stripped convention. Substituting
$V_{-1}=3pU_0/4$ and $V_0=D+(p-3/2)U_0+3pU_1/4$, obtained by cancellation
at two loops, into (1) gives necessary conditions on the bare answer.

$$
\begin{aligned}
W_{-2}&=9p^2 U_0/32,\\
W_{-1}&=3pD/4+p(3p/4-141/64)U_0+9p^2U_1/32 .
\end{aligned}
$$

This is `pole_prediction` in [Matching.lean](Matching.lean).
[checks.py](checks.py) tests it against the three mass terms at each
of 49 field degrees. The [first two predictions](predictions.md) were
committed as `dd183f3` before the results of the three-loop reductions
were supplied. Agreement of the two lower-order methods only predicts
the poles at higher multiplicities. It supplies no three-loop finite value.

## ⟨1⟩4. Match the independent inputs

**⟨2⟩1.** Call the raw adjacent and alternating traces $A,X$ with
$\operatorname{tr}1=4$ and a division by $\Gamma(1+\epsilon)^3$.
The [background calculation](../background/README.md) gives
$W=(2A+X)/(128\,4^n)$. Cyclic symmetry relates the two adjacent
pairings. The determinant supplies $-e^4/4$ and three Fourier measures
supply $(4\pi)^{-6}$ before the scale factors. Dividing by the common
$-a^2/(8\pi^2)$ gives $1/128$. The $4^n$ converts $b^{2n}$ to $z^n$.
Applying either factor twice would spoil both pole tests.

**⟨2⟩2.** Here are the finite parts before and after the mass addition,
with $P,Z,H$ defined in ⟨1⟩2. The [momentum reduction](../masters/README.md)
and [position-space integration](../series/README.md) supplied all three
bare rows independently.

| $n$ | Bare $W_0$ | Mass addition $C_0$ |
| --- | --- | --- |
| 2 | $-24203/221184+2703Z/81920$ | $4403/34560+P/192+Z/80-H/120$ |
| 3 | $-1513777/103219200-75143Z/2752512$ | $7493/268800-5P/2016-Z/168+H/252$ |
| 4 | $5621299481/45298483200+5457191Z/134217728$ | $-169313/1075200+P/384+Z/160-H/240$ |

**⟨2⟩3.** Sum the entries using (1) and ⟨1⟩3.
`four_matching`, `six_matching` and `eight_matching` check both zero poles
and the finite value for the displayed inputs over any characteristic
zero field. Since $R^3$ has unit constant term, `Window.scale_regular`
and `Window.scale_finite` allow taking its constant term after pole
cancellation. By `mass_mutation` changing the finite part of $v$ by
$\Delta$ changes the result by $pU_0\Delta$ with both poles unchanged.
This establishes the conditional claim. **QED.**

**Boundary of the proof.** Lean proves the named algebraic implications.
The numerical inputs in those theorems are explicit. The tests join the
separate calculations and include an independent exact evaluation in
Python. A formal proof from a regulated QED functional integral through
the Laurent expansion of every master and the physical on-shell conditions
remains open. A different sector, field normalisation or renormalisation
prescription requires its own inputs and checks.
