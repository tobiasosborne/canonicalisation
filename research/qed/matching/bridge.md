# Comparing the regulated integrals

The first comparison asked whether both calculations agree on the two
poles and the finite term. There is a stronger question. If the two
unknown master functions were replaced by *any* functions, would the
two answers still coincide? For four, six and eight photons the answer
is yes, for each chord pattern separately.

The comparison uses only integer polynomials. Run `bash check.sh` here.
To rederive the position-space side through eight photons run
`python3 -B bridge.py --regenerate 2 3 4`. The [full procedure](../check.sh)
also regenerates the signed momentum inputs and their reductions.

## ⟨1⟩1. Put the two reductions in the same basis

**Assumptions.** Use the [momentum](../masters/README.md) and
[position-space](../series/README.md) conventions. In this note write
$x=\epsilon$, $d=4-2x$. All integrals include $\Gamma(1+x)^{-1}$ per
loop. Call the gamma ratio $G$ and the four-mass integral in dimension
$2-2x$ $\mathcal B$, as in the position-space reduction. Assume the
radial identities, dimension shift, gamma integrals and continuation
specified there. The matrices below act on bare sums *before* weighting
the two cyclically equivalent adjacent pairings.

**Claim.** For $D=3(x-1)(2x-1)(3x-2)(3x-1)$ the momentum masters are

$$
\begin{aligned}
T &= [x(x-1)]^{-3},\\
M &= jG, \qquad j=T\frac{-2(1-x)^2(1-4x)}
                        {3(1-3x)(2-3x)(1-2x)},\\
N &= r+s\mathcal B,\qquad
 r=\frac{12-44x}{x^3D},\quad s=\frac{32x}{D}.
\end{aligned}
$$

**⟨2⟩1.** The first equality is the product of three normalised
tadpoles. For the second, insert the unit indices in the mixed banana
gamma product in [section 5](../series/README.md). Moving the gamma
arguments to one by $\Gamma(z+1)=z\Gamma(z)$ gives the prefactor $j$
and leaves
$G=\Gamma(1-x)\Gamma(1+2x)^2\Gamma(1+3x)/
(\Gamma(1+x)^2\Gamma(1+4x))$.

**⟨2⟩2.** In the same section use the radial moments $I,J$ at
$h=1-x$. Define $L_i=x^3 I_{-i}$ and $j_i=x^2 J_{-i}$. At this
dimension the normalised tadpole is $1/x$, the bubble at zero is one
and $j_0=1$, $L_0=x^3\mathcal B$. The radial recursions give

$$
\begin{aligned}
(1+i-2x)j_{i+1}&=(4x-4i-2)j_i,\\
(i-3x)L_{i+1}&=4(x-i)L_i-4x j_i.
\end{aligned}
$$

The dimension shift gives
$4(1-x)(1-2x)^2 x^3 N=16L_1+8L_2+L_3-16j_1-4j_2$.
Multiply by $3(1-3x)(2-3x)$ and eliminate $L_3,L_2,j_2$.
The right side becomes

$$
32(1-2x)(-3x)L_1 +96(2-5x)x+
24(1-3x)(4x-6)+96(1-3x)(2-3x).
$$

Substitution for $(-3x)L_1$ leaves $4(1-2x)$ times
$12-44x+32x^4\mathcal B$. Cancelling in $\mathbb Q(x)$ proves the
third equality. [Bridge.lean](Bridge.lean) checks this elimination in
`dimension_shift`. This is a rational-function calculation. It never
evaluates a pole at $x=0$. **QED.**

## ⟨1⟩2. Check without a Laurent cutoff

**Claim.** Given the triples $(t,m,n)$ in powers of $d$ and $(P,Q,V)$
in powers of $x$, the three identities

$$
tT+nr=P,\qquad mj=Q,\qquad ns=V
$$

suffice for $tT+mM+nN=P+QG+V\mathcal B$.

**⟨2⟩1.** Substitute ⟨1⟩1 and collect. This direction needs no linear
independence of the periods. `verify_sound` proves the implication for
arbitrary values of the two analytic functions wherever the denominators
are nonzero. After clearing denominators the polynomial identities apply
also to formal Laurent expansions.

**⟨2⟩2.** [bridge.py](bridge.py) uses Horner substitution to express the
[momentum data](../masters/) in $x$. It expands each cross product by
integer convolution, then checks every coefficient against the
[position-space data](channels/). For the six pairs of triples it also
emits closed Lean statements from those same integers. Run
`python3 -B bridge.py --lean` to inspect them. The generated theorems
`regulated_A_2` through `regulated_X_4` apply `verify` to the original
coefficient lists, so Lean performs its own substitution and clearing.
The proof starts at these lists. JSON parsing and production of the
lists remain separate obligations.

**⟨2⟩3.** Lean can check a large polynomial identity without expanding
it. For a formula $E$ built from $x$, integers, addition and multiplication,
let $w(E)$ replace $x$ by one, integers by their absolute values and
leave the operations in place. The sum of the absolute coefficients
is bounded by $w(E)$. For addition use the triangle inequality and
for multiplication sum the triangle inequality over the convolution.

* **⟨3⟩1.** Evaluate at the integer $b=1+w(E)$. If $E(b)=0$, its
  constant coefficient is divisible by $b$ and has absolute value
  strictly below $b$, so is zero. Divide the evaluation by $b$.
  The tail retains the same strict bound. Induction proves every
  coefficient zero. Conversely an identically zero polynomial vanishes
  at this point.
* **⟨3⟩2.** Apply this exact test separately to both denominators
  (reject the zero polynomial) and to the cross-product difference
  (require the zero polynomial). [Identity.lean](Identity.lean) proves
  `Formula.check_iff` and `Formula.certificate`. The kernel evaluates
  only integer expressions at the derived base, using arbitrary precision.
  A timeout or memory limit produces no certificate.

**⟨2⟩4.** [checks.py](checks.py) changes a sufficiently high numerator
coefficient of each channel in turn. These changes leave the two poles
and the finite term intact. The exact test rejects every change. **QED.**

## Beyond the paired calculations

The saved position-space results extend through twelve photons.
For those additional degrees the short check verifies the Laurent
projection of the three rational functions. In that projection $Q$
may have at most a third-order pole, $P+Q$ at most second order, and
$V$ must be regular. Thus only $8[x^{-3}]Q+7V(0)$ multiplies
$\zeta(3)$ in the finite part. The [position-space derivation](../series/README.md)
explains both constants. This projection does not establish a comparison
of rational functions at multiplicities lacking a second regulated input.
