# The adjacent double threshold and a geometric all-order coefficient

**Result.** In the conventions of [the series calculation](README.md),
write the integrated, single adjacent pairing at order $b^{2n}$ after
division by $\Gamma(1+\epsilon)^3$ as $P_n+Q_nG$, with $P_n,Q_n$ rational
functions of $\epsilon$ and

$$
 G=\frac{\Gamma(1-\epsilon)\Gamma(1+3\epsilon)\Gamma(1+2\epsilon)^2}
          {\Gamma(1+4\epsilon)\Gamma(1+\epsilon)^2}.
$$

Then under the stated analytic hypotheses, for every $n\ge2$,

$$
 [\epsilon^{-3}]Q_n=4\cdot 4^n,\qquad
 [\epsilon^0\zeta(3)](P_n+Q_nG)=32\cdot4^n .
$$

In $z=4b^2$ units, including the two adjacent pairings and the loop
weight $1/128$, their contribution to the finite bare $\zeta(3)$
multiplier is exactly $z^2/(2(1-z))$. Its hundred-photon coefficient
is $1/2$. This gives one component only. The alternating sector,
rational parts and on-shell matching remain essential.

The derivation has two parts. First isolate **the entire $G$ coefficient
at general regulator** by selecting a threshold branch of a two-point
integral. Then its cubic pole is local in a central momentum and can be
summed using a four-dimensional spin trace. The argument does not infer a
recurrence from the numerical values.

**Hypotheses and scope.** Use the Euclidean conventions, dimensional
continuation, vanishing of scaleless integrals, heat kernels, Fourier
inversion, Gaussian integration and IBP hypotheses of sections 1 and 5
of the [README](README.md). Work coefficientwise in $b$, at generic
$h=2-\epsilon$, continuing meromorphically to $h=2$. Use the analytic
continuation of the displayed one-dimensional beta integrals and
Feynman-parameter integrals, including the continuation of an integrated
total derivative as zero. Thresholds refer to complex continuations
of momentum squares. No on-shell charged line is inserted into the
original Euclidean integral. Equations below derive the projection
rule used here. They are paper proofs. [Adjacent.lean](Adjacent.lean)
checks particular algebraic steps and [adjacent.py](adjacent.py)
implements an independent scalar functional.

## 1. Exact projection for a scalar integral

**Claim.** In the adjacent scalar reduction of README section 5,
write the radial integral with the central massive momentum $p$ left
last. Each outer bubble has two local branches at $t=p^2=-1$.
Keeping the product of the two nonintegral branches, with the phase
specified below, and integrating it gives exactly the $QG$ part.
This holds also in any common integer dimension shift $h\mapsto h+j$.

⟨1⟩1. Write $D(q)=1+q^2$ and

$$
 F_{a,e}(t)=\int\frac{d^{2h}q}{\pi^h}\,
                 \frac{1}{D(q)^a((q-p)^2)^e}.
$$

With positive powers, Feynman combination gives

$$
 F_{1,1}=\Gamma(2-h)\int_0^1 x^{h-2}[1+(1-x)t]^{h-2}\,dx .
$$

Let $\rho=1+t$ and use $y=-tx/\rho$. Completing the new interval to
infinity gives a beta integral $B(h-1,3-2h)$, initially for
$1<\Re h<3/2$. The subtracted tail has a convergent expansion at the
threshold in **integer** powers of $\rho$ after multiplication by the
outside factor $\rho^{2h-3}(-t)^{1-h}$. Indeed its successive powers at
large $y$ are $y^{2h-4-k}$, giving $\rho^k$ after evaluation. Thus the
nonintegral branch alone is
$\Gamma(h-1)\Gamma(3-2h)(-t)^{1-h}\rho^{2h-3}$.

⟨1⟩2. Differentiate in the squared mass to raise $a$ and divide by the
appropriate signed factorial. Continue to $t>0$ and remove the constant
phase of $(-t)^{1-h}$, replacing it by $t^{1-h}$. The single-branch rule is

$$
 H_{a,1}(t)=
 \frac{\Gamma(h-1)\Gamma(a+2-2h)}{\Gamma(a)}
 t^{1-h}(1+t)^{2h-a-2}.
$$

For other photon powers, transfer the radial Laplacian in $q$ by parts
between the two propagators. Since
$\Delta_q (q^2)^{-e}=4e(e+1-h)(q^2)^{-e-1}$, the recurrence is

$$
 e(e+1-h)F_{a,e+1}
  =a(a+1-h)F_{a+1,e}-a(a+1)F_{a+2,e}.
$$

It holds for $H$ by branch selection. A missing photon gives a tadpole
independent of $p$ and its selected part vanishes. The integer shifts
of the powers do not change the nonintegral monodromy class $2h$ modulo
integers. For two bubbles the desired exponent class is $4h$.
At generic $h$ the three classes $0,2h,4h$ are distinct. The removed
double phase is unchanged when shifting $h$ by an integer. In particular,
make the selection **before** expanding at $\epsilon=0$.

⟨1⟩3. With central power $c$ and the other outer mass power $d$ the
radial functional on two unit photon powers is

$$
 \frac{1}{\Gamma(h)}
 \int_0^\infty \frac{t^{h-1} H_{a,1}(t)H_{d,1}(t)}{(1+t)^c}\,dt
 =
 \frac{\Gamma(h-1)^2\Gamma(a+2-2h)\Gamma(d+2-2h)
       \Gamma(2-h)\Gamma(a+c+d+2-3h)}
      {\Gamma(h)\Gamma(a)\Gamma(d)\Gamma(a+c+d+4-4h)} .
$$

This is a beta integral using ⟨1⟩2. At $c=0$ it agrees with the full
two-mass two-massless value of README section 5. For $c=0$ the agreement
extends to arbitrary photon powers by applying the same Laplacian
recurrence to each side. This boundary, after normalising the three
loops, is rational times $G$.

⟨1⟩4. Before radial integration the IBP derivative
$\partial_q\cdot(q-p)$ gives
$(2h-2e-a)F_{a,e}=aF_{a+1,e-1}-a(1+t)F_{a+1,e}$.
Projection preserves it by ⟨1⟩2. This is precisely the adjacent
triangle recurrence. Its boundary with no photon is killed, and its
boundary with no central propagator is retained by ⟨1⟩3.
The rank $c+e$ decreases, so induction gives the desired component.
`Adjacent.projection_unique` proves this implication for any common
triangle operation and matching boundary values. In using it, index
the first argument by the massive power minus one, so even index
zero corresponds to a positive massive power.
$G$ has poles at all positive integral $\epsilon$ by inspection, hence
is not rational. The two-channel decomposition over rational functions
is unique. QED.

[adjacent.py](adjacent.py) uses ⟨1⟩2–3 directly, with no central
triangle steps. It checks equality as rational functions at all 740
scalar index tuples reached at four photons. In `weight(H,a,b,c,e,f)`
the code uses $h=H-\epsilon$ and the central exponent is the argument
`b`. The function returns $Q$ after removing $G$ and the common gamma
normalisation.

## 2. Why a different momentum representation is legitimate here

**Claim.** The same projected integral can be computed by leaving the
central momentum in a Fourier representation of the loop, differentiating
the other factors before integrating the central radial variable.
This step matters because projection is a rule on a *representation*
of an integral. Equality of two final unprojected numbers alone would
not prove it.

⟨1⟩1. Fourier transform the translation-invariant factor of each
covariant electron kernel, using $\exp(-ip\cdot r)$ with $r=x-y$.
Under composition, the extra phase is
$\exp[b(x-y)^TT(y-z)/2]$, with $T=iJ$ as in README section 1.
Fourier transformation of the two differences gives the Weyl product

$$
 A\star B=A\exp[-(b/2)\overleftarrow\partial_\mu
                       T_{\mu\nu}\overrightarrow\partial_\nu]B.
$$

At each order only finitely many derivatives enter. Joining the photon
on a side segment simply multiplies the position kernel by the photon
kernel there. Hence the adjacent trace has order
$\Sigma\star S\star\Sigma\star S$, with
$\Sigma(p)=\int d^{2h}q\,\gamma_\mu S(q)\gamma_\mu/
 [\pi^h(q-p)^2]$. Here $S$ denotes the translation-invariant electron
symbol. All terms have the same normalisation by the zero-field Gaussian
measure. The second photon pairing of this type is counted separately.

⟨1⟩2. Fix the six proper times and a field order. Suppress their common
mass exponential. Let $u,v$ be photon times and put
$L=s_0+u$, $M=s_2+v$,
$A=s_1+s_3+s_0u/L+s_2v/M$, so $U_0=LMA$.
The two side momentum Gaussians and angular averaging of the remaining
momentum give the common radial weight

$$
 \frac{(LM)^{-h}}{\Gamma(h)} t^{h-1}e^{-At}\,dt
$$

times a polynomial in $t$ with coefficients polynomial in the times
and $L^{-1},M^{-1}$. This follows by shifting each outer momentum by
a multiple of $p$, then using Gaussian moments. The same weight lifts a
coordinate-space term $N U_0^{-h-j}$ of section 5 by taking the
polynomial $N\,t^j/((LM)^j(h)_j)$, where $(h)_j$ is a rising factorial.

⟨1⟩3. These two radial polynomials have equal Gaussian moments at
every fixed choice of times by Fourier inversion. If their difference
has coefficients $p_i$, solve

$$
 (h+i)q_i=p_i+Aq_{i-1},\qquad q_{-1}=0 .
$$

The last $q_i$ is zero because the Gaussian moment vanishes. Thus their
weighted difference is proportional to
$\partial_t(t^h e^{-At}\sum_i q_i t^i)$. In particular the primitive
requires **no division by $A$**. See `Adjacent.total_derivative` and
`Adjacent.primitive_exists` for the finite polynomial argument.

⟨1⟩4. Expand the finite primitive from ⟨1⟩3 in powers of the six times,
$L^{-1},M^{-1}$ and $t$. After the time integrations each monomial
gives two scalar bubbles (possibly with integer dimension shifts
different on the two sides), integer powers of $t$ and a central
propagator. Thus only the same three monodromy classes occur. The
class $4h$ and its double phase are unaffected by the radial derivative.
Its primitive is a sum of powers of $t$ and $1+t$ times the common
nonintegral powers. Integrating such a derivative gives zero by the
beta recurrence with meromorphic continuation. Hence the two projected
integrals agree. This also equates the shifted scalar calculation of
section 1 with the unshifted symbol calculation of ⟨1⟩1. QED.

## 3. The cubic pole is a local four-dimensional trace

**Claim.** At $n\ge2$ only the origin of the central radial integral
can give a third pole. The two projected side symbols are needed only
at leading Laurent order.

⟨1⟩1. Each side contains a single photon propagator. Derivatives in
$p$ can be applied after selecting its branch. Before those derivatives,
tensor moments reduce by projecting along $p$ and averaging the transverse
sphere. The resulting monomials use $q^2$ and
$2p\cdot q=q^2+t-(q-p)^2$.
Terms cancelling the photon have no threshold. Powers of $q^2$ reduce
against the massive denominator, leaving ⟨1⟩2 of section 1 or a polynomial
with no branch. The angular denominators involve $2h-1,2h+1,\ldots$,
regular at $h=2$. Therefore each projected symbol has at most a simple
pole. A numerator of momentum degree $m$ over $D(q)^a$ contributes
at most $O(|p|^{2h-2+m-2a})$ after projection, by the explicit power in
$H_{a,1}$. In this bound take real parts for complex exponents.

⟨1⟩2. The electron symbol at order $b^j$ falls as
$O(|p|^{-1-2j})$ or faster, term by term in its heat expansion below.
For example a term $s^\ell (q^2)^k b^j$ from expanding
$\exp[-q^2(\tanh(bs)/b-s)]$ has $\ell=j+k$.
The same bound with one more inverse momentum holds for each derivative.
By ⟨1⟩1 the side convolution adds at most $2h-2$ to this exponent.
Each star power introduces two momentum derivatives. Consequently the
projected product at field order $b^{2n}$ is
$O(|p|^{4h-8-4n})$ at infinity, before the radial measure. For $n\ge2$
there is no further pole there near $h=2$.

⟨1⟩3. At the origin, powers in the radial measure and in the two
selected branches give $t^{1-h}=t^{-1+\epsilon}$ times an ordinary
Laurent expansion after angular averaging. Derivatives and contractions
shift exponents by integers. Only the constant Laurent coefficient
multiplying $t^{-1+\epsilon}$ contributes another pole. Equivalently,
after taking each leading symbol at $h=2$, extract the coefficient of
$t^{-2}$ **before** the $t\,dt$ radial measure. This coefficient is
the normalised spherical average of the homogeneous momentum-degree
$-4$ part. Denote this functional, including the spin trace, by
$\mathcal R$. It is cyclic under $\star$. Indeed the degree $-4$
part of a total derivative is the divergence of a degree $-3$ vector
field. Its annulus integral has equal inner and outer fluxes, hence
zero logarithmic coefficient. Integration by parts in each star
product now gives cyclicity by antisymmetry of $T$.

⟨1⟩4. By ⟨1⟩1–3 all angular, spin and differential operations needed
for the third pole are regular at $h=2$ after extracting the two side
poles. Set the spectator dimension to zero **only for this pole**.
Neither division by $\Gamma(1+\epsilon)^3$ nor multiplication by
$G=1+O(\epsilon^3)$ changes it. QED.

## 4. Projecting one side before the spin trace

**Claim.** Set $P=\gamma\cdot p$, $K_j=i\gamma_{2j-1}\gamma_{2j}$ for
$j=1,2$, $K=K_1+K_2$, $W=K_1K_2$. For the following algebra all four
directions are physical. After removing $-1/(2\epsilon)$ from a
projected side, its leading symbol is

$$
 \Sigma_*(p)=4(1+t^{-1})+iP(1-t^{-2})
              -i b\,\{P,K\}/t^2 .
$$

⟨1⟩1. With $w=\tanh(bs)$, $\tau=w/b$ and $Q=\gamma\cdot q$,
Fourier transformation of the segment in README section 1 gives
$$
 S(q)=\int_0^\infty ds\, e^{-s-\tau q^2}
 [1-i(Q+w\gamma\cdot Tq)](1+wK+w^2W).
$$
The Gaussian transform gives $\operatorname{sech}^2(bs)$, cancelling the
two $\cosh(bs)$ factors in the spin exponential. Multiplication by the
coordinate difference becomes $i\partial_q$ and gives the displayed
derivative numerator.

⟨1⟩2. On plane $j$, $\gamma\cdot Tq_j=-Q_jK_j$ and
$K_j^2=1$. The vector product in ⟨1⟩1 is therefore
$(1-w^2)(Q+w\{Q,K\}/2)$ before its $-i$ factor.
Conjugation summed over the four gamma matrices multiplies grade $r$
by $(-1)^r(4-2r)$, by the Clifford relations. In particular the
grade-two spin term drops out.

⟨1⟩3. From section 1 use the following replacements after stripping
$-1/(2\epsilon)$,
$$
 D(q)^{-a}\longmapsto H_a,\qquad
 H_1=1+1/t,\quad H_2=-1/t,\quad H_a=0\quad(a\ge3).
$$
Rotational projection gives $Q D(q)^{-a}\mapsto P V_a$ with
$V_a=(H_{a-1}+(t-1)H_a)/(2t)$ and $H_0=0$.
Thus $V_1=(1-t^{-2})/2$, $V_2=t^{-2}$,
$V_3=-1/(2t^2)$ and $V_a=0$ for $a\ge4$.

⟨1⟩4. After expanding the heat exponential, a multiplier $s^\ell$
integrates to $\ell!D(q)^{-\ell-1}$. Each additional $b$ costs at
least one inverse massive denominator power even after cancelling
powers of $q^2$, by section 3 ⟨1⟩2. For the scalar only order zero
survives, as the first correction is quadratic. For the vector,
orders above two vanish, and the quadratic coefficient from
$(1-w^2)e^{-(\tau-s)q^2}$ gives
$-2D^{-3}+2q^2D^{-4}=-2D^{-4}$, also killed.
The linear term $w\{Q,K\}/2$ uses $V_2$. Apply the grade weights
from ⟨1⟩2 to obtain the claimed symbol. QED.

## 5. Evaluating the trace at every order

**Claim.** The coefficient of $b^{2n}$ in
$\mathcal R(\Sigma_*\star S\star\Sigma_*\star S)/4$
is $4\cdot4^n$ for $n\ge2$.

⟨1⟩1. In this step write juxtaposition of operators for the star
product, using explicit pointwise fractions when converting symbols.
The momentum commutators are $[p_i,p_j]=-bT_{ij}$. Thus
$D=P^2=t-bK$ and $S=(1-iP)/(1+D)$ by the covariant Dirac resolvent.
The operator $D$ commutes with $P,t,K$. The symbol $u=1/t$ is the
two-sided star inverse of $t$, and $uPu$ has symbol $P/t^2$.

* ⟨2⟩1. For a symbol $f$, left multiplication by $t$ gives
  $tf-bp^TT\partial f-b^2\Delta f/4$ pointwise. Both $1/t$ and
  $P/t^2$ are harmonic off the origin in four dimensions.
* ⟨2⟩2. Therefore $t\star(1/t)=1$ and
  $t\star(P/t^2)=P/t+b(\gamma\cdot Tp)/t^2=P\star(1/t)$.
  These identities are in Laurent symbols on a punctured neighbourhood,
  as appropriate for the coefficient functional of section 3.

Consequently the side operator is
$4(1+u)+iP-iu(P+b\{P,K\})u$.

⟨1⟩2. There are two rank-one active spin states $K=\pm2$ on $W=1$.
$P$ interchanges chirality and maps these into $K=0$ on $W=-1$.
For their projectors $\Pi_\pm$, the partners have projectors
$P\Pi_\pm P/D$. These are orthogonal and sum to the passive projector
because $P^2=D$. The inverse is formal off the origin.
Cyclicity of $\mathcal R$ moves a diagonal passive trace back to its
active partner. On each pair set $D=x$, $\lambda=\pm2b$, so $t$ acts
as $x+\lambda$ and $x$, respectively. By ⟨1⟩1, the diagonal entries of
$\Sigma_*$ are
$$
 a=4(1+1/(x+\lambda)),\quad d=4(1+1/x),
$$
and each off-diagonal entry is the corresponding $iP$ with common
factor $c=1-(1+\lambda)/(x(x+\lambda))$.
Using $P^2=x$ the sum of the two diagonal entries of $(\Sigma_* S)^2$ is
$$
 F_\lambda(x)=
 \frac{(a+xc)^2+(d+xc)^2-2x(c-a)(c-d)}{(1+x)^2}.
$$

⟨1⟩3. On the active projector, $\mathcal R$ applied to an operator
function of $t$ extracts the ordinary $t^{-2}$ coefficient of that
function. For nonnegative powers star products of polynomials stay
polynomial. For $t^{-1}$ the inverse is exact by ⟨1⟩1. For the
$k$th inverse star power, $k\ge2$, the leading symbol is $t^{-k}$
and every star correction has lower homogeneous degree. These facts
prove the rule by linearity at each field order. Therefore for the
paired trace take the contour residue of
$(x+\lambda)F_\lambda(x)$ around both $0$ and $-\lambda$, excluding
$-1$. Equivalently expand in $\lambda$ first on a fixed small circle,
then take the Laurent coefficient. This prescription keeps the pole
that moves into the origin with the field.

⟨1⟩4. The following partial fraction identity involves no division by
$\lambda$,
$$
\begin{aligned}
 (x+\lambda)F_\lambda(x)={}&2x+2\lambda-6
 -\frac{8\lambda^2}{(1-\lambda)(x+1)}+\frac{16\lambda}{x^2}\\
 &+\frac{R_\lambda x-2(9\lambda^2+2\lambda+1)}{x(x+\lambda)},\\
 R_\lambda={}&\frac{2(9\lambda^2-8\lambda+3)}{1-\lambda}.
\end{aligned}
$$
[Adjacent.lean](Adjacent.lean) proves the cleared polynomial
identity in `block_decomposition`. Only the last term contributes
to the enclosed residue, giving $R_\lambda$ by its $x^{-1}$ term at
infinity.

⟨1⟩5. Sum the two signs and multiply by $1/4$ from the two stripped
side poles,
$$
 \frac{R_{2b}+R_{-2b}}4
 =\frac{3+4b^2}{1-4b^2}=3+\sum_{n\ge1}4\cdot4^n b^{2n}.
$$
See `Adjacent.add_blocks` and `Adjacent.geometric` for the rational
algebra and the recurrence. By sections 1–3 this gives the cubic
coefficient of $Q_n$ at every $n\ge2$. There are at most three poles
by the same argument. The expansion $G=1+8\zeta(3)\epsilon^3+
O(\epsilon^4)$ now yields the stated multiplier. Given this geometric
recurrence, `Adjacent.adjacent_weight` and
`Adjacent.hundred_photon_adjacent` check the pairing and field
normalisation at all relevant indices and at $n=50$. QED.

**Limits and a check against overextension.** The unrenormalised
vacuum term has an extra contribution at infinity. Direct reduction
gives $[\epsilon^{-3}]Q_0=4$, whereas the local trace alone gives 3.
The proof therefore uses its ultraviolet hypothesis essentially. The
calculation does not determine the all-order rational part from the
leading symbol. Continuing to lower poles requires retaining evanescent
terms and the nonlocal radial integral. No claim about the full
large-order behaviour follows from this single geometric contribution.
