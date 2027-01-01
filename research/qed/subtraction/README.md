# Local subtraction for the crossed spinor graph

For one raw ABAB pairing let $X_n$ denote the coefficient of $b^{2n}$
divided by $\Gamma(1+\epsilon)^3$, including the full trace.
Use the [series conventions](../series/README.md), $n\ge2$,
$d=4-2\epsilon$, $h=d/2$, and the one-loop and **bare** two-loop
coefficients $U,V$ of $z^n$ in [diagonal.py](../twoloop/diagonal.py).
Put $p=4-4n$ and $p_1=p-2\epsilon$. Then

$$
\boxed{X_n=I_n+4^{n+1}\left[
 (16-24\epsilon+4\epsilon^2)\frac{V}{\epsilon}
 -(6-7\epsilon+\tfrac92\epsilon^2)\frac{p_1 U}{\epsilon^2}
 \right]+O(\epsilon).}
$$

$I_n$ is an absolutely convergent **four-dimensional** integral
defined in §1. The factor $1/(128\,4^n)$ for the stripped effective
action, the two adjacent contractions and on-shell matching are separate.
No three-loop master or pole cancellation is assumed.
[The arc regulator](arcs.md) gives a second prescription adapted to
the two arc coordinates. It converts the Laurent constant calculated in
exactly four dimensions to the finite part of the same raw pairing.
[The exact bulk evaluation](bulk.md) computes this constant through
ten photons from the original heat-kernel moments using the odds ratio
of the arcs. The two integrations use no three-loop master values.
A third evaluation, by [logistic moments](../crossed/bulk/README.md),
takes the same constant through 100 photons. It agrees with the previous
one where both reach, and after the arc conversion with every stored
row of the [scalar stream](../matching/streamed.csv).

Run `bash research/qed/subtraction/check.sh` from the repository root.
[The producer](subtraction.py) prints the three rational slots to add
to the integral. For $n=2$ they are $-32/5,176/15,13976/405$. They depend
on the extension chosen in §1, even though the sum with the integral does
not. The [checks](checks.py) compare both poles with all seven saved
[exchange](../exchange/bare.txt) rows and, using the independent
[adjacent](../adjacent/bare.txt) rows, with [mass matching](../matching/README.md)
through 100 photons. The wrong sunset slope passes both pole tests.

The default check also computes the four-photon integral, including
its rational and period terms. Add `--full` for the six- and eight-photon
calculations or `--extended` to include ten photons. Each order must
also match the three finite channels of the logistic calculation. Run
`python3 -B research/qed/subtraction/bulk.py 2` for a single order.
The calculation shares the unintegrated heat kernel with the series
method. Its reduction and integration are independent.

## 1. Subtract eight faces with eight intersections

**Analytic inputs.** Use the massive Euclidean kernel, Feynman gauge,
Wick and spin rules of [series §§1–2](../series/README.md) with four
physical axes and $d-4$ spectators. The sector is the local all-plus
one-particle-irreducible action with one electron circuit. Use ordinary
Gaussian, beta and gamma integrals and continuation from positive small
$\epsilon$ at fixed field order. No interchange with a summed weak-field
series is needed. In the formulas below use $w$ for the field, so the
massive times can be $(a,b,c,t)$ in cyclic order. Photon $u$ closes $a,b$
and $v$ closes $b,c$. Write

$$
 m=d-2,\quad f=d^2-6d+4,\quad g=d^2-10d+8,\qquad
 C_n=(1-2n)[x^{2n}]x\coth x,\quad j=2n-2.
$$

Here $m$ is a dimension polynomial, with the physical mass set to one.
Let $K$ be the raw coefficient density of X including $e^{-a-b-c-t}$
and the spectator determinant. Let $S(c,t,v)$ be the corresponding
two-loop coefficient density **without** its exponential. Use no gamma
normalisers inside the densities. Define

$$
 A=a+u,\quad C=c+v,\quad D=AC+b(A+C),\quad
 P=(A+b)v+ab,\quad Q=(C+b)u+bc,\quad R=ac-uv .
$$

For the triangle on $a,b,u$, the parent leaving $t$, and their nested
limit, respectively, use

$$
\begin{aligned}
 T &= -\frac{m^2 e^{-a-b-c-t}}{2(A+b)^{h+1}} S(c,t,v),\\
 L &= e^{-t-A-C} C_n t^{\epsilon}
 \left[
  2t^j\frac{-d[m^2(A+C)+fb]}{D^{h+1}}
  +p_1 t^{j-1}\frac{-m^3(CP+AQ)+mg bR}{D^{h+2}}
 \right],\\
 N &= -\frac{m^2 e^{-a-b-t-C}}{2(A+b)^{h+1}} C_n t^{\epsilon}
 \left[\frac{4d\, t^j}{C^h}+\frac{2m p_1 t^{j-1}v}{C^{h+1}}\right].
\end{aligned}
$$

**Claim.** With the sum over the four rotations (also exchange $u,v$
on an odd rotation), and $N'$ the reflection of $N$ exchanging
$a,c$ and $u,v$, put
$$
 I_n=\int_{\mathbb R_+^6}
 \left.\left[K-\sum_{\rm rot}(T+L-N-N')\right]\right|_{\epsilon=0}
 \,da\,db\,dc\,dt\,du\,dv .
$$
The bracket has a power margin of convergence around zero. Its
normalised integral gives $I_n+O(\epsilon)$.

⟨1⟩1. **Find all the logarithms.** In an ordered sector of small times
let $J$ be a successive initial segment and $\nu_J$ the minimum number
of its edges in a polynomial monomial. Include the measure, using the
scale convention $d\lambda/\lambda$. At Wick rank $k$ use the bound
$$
 |J|-(2+k)\nu_J(U_0)+\sum_{ij}\nu_J(W_{ij})
 +4[\{a,b,c,t\}\subseteq J] .
$$
Here $U_0$ is the zero-field determinant, unrelated to the one-loop
coefficient $U$. Its positive spanning-tree complement monomials have
a common minimiser for a chain of $J$ by the greedy forest in order of
increasing times. Each coefficient of a charged determinant has at least
the same valuation. The explicit phase terms in a marked minor are
included in the minimum. With all electrons shrinking, each field power
provides another electron time, including the phase terms by inspection
of their unselected edges. At order $2n$ this gives at least four.
Expanding a denominator about $U_0$ costs no further inverse powers.
Small $\epsilon$ shifts these bounds continuously.

* ⟨2⟩1. In [Subtraction.lean](Subtraction.lean), `all_faces` and
  `marginal` check all 63 subsets against the ten partial matchings.
  Bits of each monomial mask are $a,b,c,t,u,v$ in increasing order.
  The lists come from the rooted minors of [kernel.py](../series/kernel.py).
  The check is also run from those minors directly in Python. The only
  zero bounds are the four rotations of $a,b,u$ and of $a,b,c,u,v$.
  Only a contraction of the two hard slashes survives on a triangle.
  On a parent one internal hard pair is necessary. A second pair
  then meets $t$.
* ⟨2⟩2. One triangle can lie in a parent in either of two ways.
  The two children overlap on the middle electron. No chain contains
  both, and no product of two triangle projections occurs. This agrees
  with the [marked-forest classification](../forests/README.md).

⟨1⟩2. **Triangle.** Shrink $a,b,u$. The determinant becomes
$(A+b)$ times the sunset determinant, and the internal contraction
is $-1/(2(A+b))$ in the full metric. The two Clifford contractions
supply $m^2$ by $\sum_\mu\gamma_\mu\gamma_\nu\gamma_\mu=-m\gamma_\nu$.
The remaining spin sum is precisely $S$. This gives $T$.

⟨1⟩3. **Parent.** Let $s=\sinh(wt)/w$, $z=\cosh(wt)$.
The leading physical determinant is $sD$ and the zero-field one is
$tD$. For marks $01,12,02,23,03,13$ in that order, the respective
physical minors are
$$
 -sC,\quad -sA,\quad sb,\quad -P,\quad -Q,\quad R.
$$
Use $t$ instead of $s$ for spectator marks. These follow by taking
the lowest short degree in the rooted minors. Explicit phase terms
are higher. For example $D=(A+b)(C+b)-b^2$ (`hard`).

* ⟨2⟩1. With the Wick halves included, the trace for one internal
  pair is $d m^2(1+\cosh(2wt))$ for $01,12$ and
  $-d f(1+\cosh(2wt))$ for $02$. For two pairs it is
  $-m^3$ for $01|23,12|03$ and $mg$ for $02|13$, times
  $4z$ on a physical long slash or
  $(d-4)(1+\cosh(2wt))/2$ on a spectator long slash.
  One finite verification is `test_trace`. It sums the signed
  two-plane routes of series §2, sets the short frequencies to zero,
  and checks these polynomials at five distinct dimensions. Degree at
  most four follows from at most four independently coloured arcs.
* ⟨2⟩2. The first coefficient uses
  $[w^{2n}]z^2/s^2=C_n t^j$ by the derivative of $\coth$.
  The long physical slash uses
  $z/s^3=-\partial_t(s^{-2})/2$, hence $4(1-n)C_n t^{j-1}$.
  The long spectator adds $(d-4)C_n t^{j-1}$. The sum gives
  $p_1 C_n t^{j-1}$ (`long_slash`). This proves the density in $L$
  up to its extension away from the face.

⟨1⟩4. **Intersection.** At the $a,b,u$ limit of $L$, replace $D$ by
$C(A+b)$ and $CP+AQ$ by $C(A+b)v$. The $bR$ term is subleading.
Conversely at $c,v$ small the sunset determinant becomes $sC$,
its sole marked minor $-v$. Its scalar spin trace is $4dz^2$,
and its slash trace, including the half, is $-2m$ times the same
two long-slash factors as in ⟨1⟩3. The two limits give the bracket
of $N$ with the common triangle factor. The reflected child gives $N'$.

⟨1⟩5. **Extensions and convergence.** The different exponentials are
intentional. At the parent, $L$ agrees with $K$ and $N,N'$ with the
two contained $T$ terms to leading order. At a triangle $K-T$ cancels,
and each parent meeting this triangle matches its child there.
The artificial sunset endpoint $c,v\to0$ of $T$ cancels with $N$
since their remaining damping is identical. The other endpoint is
handled at the other parent. See `forest`, `overlap`, `artificial`.

* ⟨2⟩1. For completeness, the short factors of $L$ satisfy
  $0\le P,Q\le D$ and $|R|\le AC\le D$. Their absolute integrands
  are bounded up to long powers by $(A+C+b)D^{-h-1}$.
  At zero regulator, order the three variables $A,C,b$, with measure
  $AC\,dA\,dC\,db$ after using the two bounded fractions. $D$ is
  comparable to the product of the largest two. Only the entire
  triple or a smaller pair $A,b$ or $C,b$ gives zero margin.
  For $T$ the sunset denominator is comparable at zero field to
  $ct+(c+t)v$. Its only marginal subsets are $c,v$ and $t,v$
  by the same count, with both electrons shrinking gaining $2n$.
  For $N$ the two factors $A+b,C$ have just the two logarithms
  $a,b,u$ and $c,v$ and their union. The long powers are positive.
* ⟨2⟩2. In ordered small-time sectors factor the successive minima
  in each denominator. For the new denominators the simultaneous
  minimum follows directly by choosing the largest terms in each sum
  or the two largest of $A,C,b$. The residual inverse powers are smooth
  on the closed ratio cube. On any marginal coordinate the terms with
  zero margin have the same regulator exponent within each cancelling
  group, $\epsilon$ for one loop and $2\epsilon$ for two. Equivalently
  group by the complete vector of regulator exponents before taking
  Taylor remainders. Indeed at a marginal coordinate its leading
  densities agree as functions of **all** other ratios and of
  $\epsilon$. Distinct remaining fractional powers cannot cancel as
  germs for generic small irrational $\epsilon$ (separate the powers
  one variable at a time). Thus the smooth coefficient in each group
  vanishes there. Division by each such coordinate gains a positive
  power simultaneously, including at the nested corner.
* ⟨2⟩3. At infinity the unweighted photons of $K,T,N$ have
  $u^{-2+\epsilon}$ or $v^{-2+\epsilon}$ decay or better. More
  explicitly, invert a large photon, factoring its linear power from
  each determinant. The remaining monomials with the inverse photon
  cannot lower any small-set determinant valuation, since a spanning
  tree using that large edge can exchange it for a circle edge.
  For $L$ take $b\ge1$, so $D\ge b(A+C)$ and its bound in ⟨2⟩1
  is integrable even at $A+C=0$ and $b=\infty$ together.
  These inversions leave the same cancellations for the faces still
  available. Polynomial growth in damped variables is harmless.
  Each separate integral therefore exists for small positive
  $\epsilon$, and the subtracted one has an integrable margin also
  at zero. Logarithms from differentiating with respect to the
  regulator preserve a slightly smaller margin. This proves the claim.
  QED.

## 2. Integrate the local terms

**Claim.** The boxed restoration follows from §1, with no unspecified
self-energy or vertex constants. Write $G=\Gamma(1+\epsilon)$ and
$M=2 C_n\Gamma(j+1+\epsilon)/G=-p_1 4^n U$.

⟨1⟩1. Integrate $u$ in $T$, then use $a+b$ and $a/(a+b)$.
The normalised triangle is $\tau/\epsilon$ where $\tau=-m^2/(2h)$.
The sunset gives $-16\,4^n V$. Thus $T/G^3$ integrates to
$(16-24\epsilon+4\epsilon^2)4^n V/\epsilon+O(\epsilon)$.
The same triangle in $N$ multiplies the $C$ integral with uniform
$v/C$ and mean $1/2$. Integrate $t$ using $p_1=-2(j+\epsilon)$.
This gives $M\nu/\epsilon^2$, $\nu=2\tau(d-m/2)$.

⟨1⟩2. In $L$ use that same long integration and factor $M$.
At fixed $A,C$ the two uniform fractions have means $a=A/2,c=C/2$.
The numerators are separately affine in the fractions, giving
$\langle R\rangle=0$ and $\langle CP+AQ\rangle=(A+C)D/2$
(`means`). For $D^{-h-1}$ the $b$ integrals with weights $1,b$ are
$$
 \frac{(AC)^{-h}}{h(A+C)},\qquad
 \frac{(AC)^{1-h}}{h(h-1)(A+C)^2},
$$
by substituting $D$ and subtracting primitives (`b_moment`).
After the measure $AC$ the remaining weights are independent gamma
densities of shape $\epsilon$, times $1/\epsilon^2$. The mean of
$AC/(A+C)^2$ is $\epsilon/[2(1+2\epsilon)]$ by the beta recurrence
(`beta_step`). The result is $M\lambda/\epsilon^2$ with
$$
 \lambda=\frac{-d m^2+m^3/2}{h}
 -\frac{d f}{h(h-1)}\frac{\epsilon}{2(1+2\epsilon)} .
$$

⟨1⟩3. Through order two, $\lambda=(-6,15,-9/2)$ and
$\nu=(-6,11,-9/2)$. Hence $\lambda-2\nu=(6,-7,9/2)$.
Theorems `jets` and `unique` verify these divisions with the units
cleared. Sum four copies of $T+L-2N$ after integration (`restore`).
With $F$ the stripped two-loop on-shell coefficient the poles divided
by $4^n$ are $24pU_0$ and
$64F+20pU_0-48U_0+24pU_1$ (`prediction`). A shift in $V_1$ changes
only the finite answer (`mutation`). QED.

**Proof boundary.** Lean checks the finite mask census, local identities
and Laurent algebra over rationals. Spin enumeration, identification of
the masks with the rooted determinants, power counting, integration and
analytic continuation are paper arguments with the stated inputs.
No Lean correspondence theorem for Python is assumed. The tests reject
wrong poles, a missing range and invalid orders. An interrupted or
failed run gives no certificate.
