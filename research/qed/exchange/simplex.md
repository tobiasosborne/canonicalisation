# Integrate the scale before generating the spinor series

**Result.** In the [fixed-dimension crossing recurrence](README.md) the
four electron times can be replaced by three simplex coordinates throughout
the calculation. The required scalar moments all have a simple electron
propagator. At coefficient $n$, at most $4n+4$ total extra electron powers
are needed, in three variables. The mass dependence is generated with
three previous polynomial rows. The number of stored coefficients for
a single target is $O(n^3)$ with $O(n^4)$ coefficient operations in the
bulk part of the recurrence. These counts exclude integer bit costs,
the lower-loop calculation and evaluation of the scalar moments.
The algorithm has been [run at every order](../matching/streamed.md) from
$n=2$ to $50$, through 100 photons.

**Assumptions.** Keep all hypotheses of [the unprojected calculation](README.md).
Use the Laurent projections of the [scalar stream](../tables/README.md)
including its exceptional low degrees. Each unprojected scalar input has
pole order at most three in the chosen channel. Assume analytic continuation
with auxiliary powers before identities are specialised to singular indices.
Analytic estimates below use the sector bounds in §2 of the unprojected
calculation. [Simplex.lean](Simplex.lean) checks the named algebraic steps
and a conditional reconstruction theorem. It does not formalise analytic
continuation, the sector bounds or the C++ and Python implementations.

## 1. A three-step Euler equation for the mass factor

Write the dimensionless field as $w$, temporarily freeing $b$ as a simplex
coordinate. For inverse photon times $x,y$ and electron times $t$, substitute
$t=\lambda(a,b,c,d)$, $(x,y)=\lambda^{-1}(X,Y)$ with
$a=1-b-c-d$. Let $k$ count Wick pairs, $h=2+k$, $j$ be the remaining phase
power and $p,q$ the powers of $X,Y$. Set $r=2j-k-p-q$, $M=2n-k$.

⟨1⟩1. The measure including $U^\epsilon$, $x^p y^q C^j D^{-h-j}$ and
the volume form yields $\lambda^{r+3\epsilon}d\lambda/\lambda$.
The pre-transfer source at order $2(n-j)$ has electron degree
$2(n-j)+p+q$ before the additional Taylor powers of the mass exponential.
Each $X$ or $Y$ in a mark costs one power of inverse scale, explaining
the extra $p+q$. Change field indeterminate to $w\lambda$ in all
source factors. The radial gamma index is always $M+3\epsilon$
(`radial_index`). With $v=(a,b,c,d)$ the mass exponential becomes
$\exp(-\lambda F)$, where

$$
 F=\sum_{i=0}^3\frac{\operatorname{atanh}(wv_i)}{w}.
$$

Thus after division by $\Gamma(1+3\epsilon)$ the source has multiplier
$\Gamma(M+3\epsilon)F^{-M-3\epsilon}/\Gamma(1+3\epsilon)$.
The artificial divisor is restored at the scalar step. At fixed field
degree this identity also follows by expanding $\exp[-\lambda(F-1)]$
and using the gamma recurrence term by term.

⟨1⟩2. The bulk source needs $G=F^{-M}$. Put
$\sigma_i=(1-w^2v_i^2)^{-1}$, $S=\sum v_i\sigma_i$,
$E=b\partial_b+c\partial_c+d\partial_d$. The omitted coordinate moves
by $Ea=a-1$. Consequently

$$
 EF=S-\sigma_0,\qquad w\partial_w F=S-F,\qquad
 S E G=(S-\sigma_0)(w\partial_w-M)G .
$$

The last equation follows by the chain rule (`mass_flow`).
Clear the product of the four denominators. Each summand of $S$ then
contains just three quadratic factors (`clear_mass`). Write $L,W$ for
the cleared $S,S-\sigma_0$ and use a subscript $u$ for order $w^{2u}$.
We have $L_0=1$, $W_0=0$ (`mass_pivot`). The equation is

$$
 E G_u=\sum_{v=1}^{\min(3,u)}
 [(2(u-v)-M)W_v G_{u-v} - L_v E G_{u-v}].
$$

Here $v$ is a row number in the sum. A monomial of positive total degree
$s$ is determined by division by $s$. Degree zero is supplied separately
by $G(w,0,0,0)=(\operatorname{atanh}(w)/w)^{-M}$. The latter coefficients
follow by logarithmic differentiation and multiplication by
$\operatorname{atanh}(w)/w$. The right side at degree zero must vanish.
`mass_exact` and `mass_unique` prove reconstruction at sufficient
recursion depth and uniqueness for any supplied vertex and causal right
side. There is no assumption of a linear recurrence of bounded size
for the integrated coefficients.

⟨1⟩3. Scale all $G_u$, $0\le u\le n$, by the same integer
$D_n=\prod_{3\le p\le 2n+1,\ p\ \mathrm{prime}}p^{\lfloor 2n/(p-1)\rfloor}$.
If $p^v$ divides $2i+1$ then $v(p-1)+1\le p^v\le 2i+1$
(`factor_cost`). Products add those costs (`scale_product`).
The integer-binomial expansion of $(1+(F-1))^{-M}$ now gives integrality,
since the only denominators in $F-1$ are odd $2i+1$ at order $2i$.
The C++ recurrence checks each nonzero Euler division for exactness.

⟨1⟩4. Before expanding, [simplex.py](simplex.py) groups the physical
spin rows as in [the reference implementation](exchange.py). At a
frequency $\pm2$ leg use numerator $(1\pm wv_i)^2$ over
$1-w^2v_i^2$. The chosen representatives have these legs exactly at
$0,2$ for rank zero, at $0$ for rank one, and nowhere for rank two.
`kernels` checks this property. The other factors are polynomials.
Retain even total field powers of the numerator, as its denominator
and mass multiplier are even. A short geometric division followed
by multiplication by the fixed numerators yields the bulk sources.
Each coefficient of $G_u$ has simplex degree at most $3u$, since
$[w^{2i}](F-1)$ has degree $2i+1\le3i$ for $i\ge1$.
Including marks gives the bound $3u+p+q$. QED.

## 2. Carrying the derivatives to the simplex

⟨1⟩1. On a homogeneous electron polynomial of degree $s$ with the
reference exponential $e^{-\sum t_i}$, projection means substitution
of $v_i$ and multiplication by
$g(s+r)=\Gamma(s+r+3\epsilon)/\Gamma(1+3\epsilon)$.
One application of the transferred operator $J$ uses parameter $r-1$
at its output. The terms of degree $s+1$ therefore retain their
gamma factor, and the degree $s+2$ term gains $s+r+3\epsilon$.
This operation respects deletion of the redundant coordinate. In
fact $J(A P)=A J(P)-\psi P$ for $A=\sum t_i$, and $A$ on a homogeneous
term represents multiplication by $s+r+3\epsilon$. The two ways of
passing an $A$ through the derivative agree by `radial_transfer`.
Equivalently the resulting derivative field on $A=1$ is tangent
to that hyperplane.

⟨1⟩2. On $b^i c^j d^l$, now using $j$ as the second exponent in this
formula only, put $N=i+j+l+r$. The transformed multiplier is

$$
 (k-\epsilon)(a-b+c-d)+ib-jc+ld+
 (N+3\epsilon)(a^2-b^2+c^2-d^2).
$$

Expanding $a=1-b-c-d$ gives the eight terms of `derivative`
(`projected_adjoint`). The second application uses $r-1$.
Only the final pair into the unshifted bulk requires the regulator
corrections of the adjoint, by [the reference transfer](README.md#3-remove-every-extra-phase-dimension).
Multiply its two linear coefficient jets through quadratic order
(`two_steps`). In-place traversal by decreasing simplex degree is
valid since all off-diagonal terms strictly increase degree.

⟨1⟩3. A source at $u$ is lowered at most $n-u$ times, gaining at most four
degrees per step. Thus the bound in §1 ⟨1⟩4 becomes $4n+4$ at worst
(`degree_bound`). The $(p,q)$ bulk branch into $(p-1,q-1)$ changes
neither this degree nor $r$ when the phase power decreases. It has
the same $m=q-p$. By the marked reflection we only need $q\ge p$.
Process increasing $p$ within each $m$. The receiving polynomial has
already been advanced to the next phase degree. This explains why
processing each $m$ in a separate run and summing is equivalent.

⟨1⟩4. In the descending step at phase order $j$, let
$D_j'=2j(2k+2j+1)$. The stored bulk polynomial is multiplied by
$D_n$ from §1 and by $R_j=6\prod_{i=j+1}^n D_i'$. Hence the next
row already has its required division when the squared derivative
and mixed term are added. The new source is multiplied by $R_{j-1}$
(`scaled_step`). The factor $(M-1)!$ is common to the bulk
and is restored once at the end. QED.

## 3. Photon endpoints

⟨1⟩1. At $p=0$, $q=m$, write $L=(a+d)(b+c)$. The factor multiplying
$L^{-m}$ in the endpoint of the reference recurrence contains

$$
 (-1)^{j-1}\binom{k+j}{j-1}
 \frac{m!\,(k+j-m)!}{(k+j)!}
 = (-1)^{j-1}\frac{\binom{k+j-m}{j-1}}{\binom{k+1}{m}} .
$$

The denominator divides 6. The remaining integrand includes $C^{j-1}$.
With $A=1$ the power of $A$ disappears. Accumulate all endpoint terms
in one polynomial for this $m$. On each descent multiply the previous
endpoint accumulator by $C D_j'$ and subtract four times the displayed
factor times the current scaled bulk polynomial. The additional factor
$D_j'$ on the pre-existing accumulator changes its scale to $R_{j-1}$.
The incoming term already includes the required extra division by $D_j'$
in going from $R_j$ to $R_{j-1}$. See `scaled_boundary` and
`projected_contact`.

⟨1⟩2. For $b^i c^j d^l$ integrate at fixed $x=b+c$ in the simplex and
then integrate $x$. This gives

$$
 \frac{i!j!}{(i+j+1)!}\frac{1}{l+1}
 \mathrm B(i+j+2-m,l+2-m).
$$

Each argument is nonnegative. At one zero argument and the other
positive integer $v$, the finite lower-cutoff value is $-H_{v-1}$,
by subtracting 1 from $(1-x)^{v-1}$ and using the geometric sum.
At two zeros the finite value is 0 by partial fractions with matching
cutoffs. This is a linear evaluation using one common cutoff, and all
endpoint divergences cancel because the original mixed derivative
is integrable before expanding the simplex coordinates. The code checks
both logarithm coefficients for exact cancellation.

⟨1⟩3. For $t=i+j$, the multiplier of $i!j!$ in the regular cases
$m=0,1,2$ respectively reduces to

$$
 \frac{l!}{(t+l+3)!},\qquad
 \frac{l!}{(t+1)(l+1)(t+l+1)!},\qquad
 \frac{(l-1)!}{t(t+1)(l+1)(t+l-1)!}.
$$

Let $N$ be four more than the degree of the accumulator and let
$L_N=\operatorname{lcm}(1,\ldots,N)$. Then $L_N^2N!$ clears all
three fractions. In the last case one $L_N$ clears $t(t+1)$ by
`consecutive`, and the other clears $l+1$. The excluded cases at
$m=2$ have multiplier a harmonic number divided by $(t+1)!(l+1)$
with its sign as in ⟨1⟩2 or are zero. The same scale suffices.
The integer divisions are checked by `boundary`. QED.

## 4. Restoring dimensional terms

⟨1⟩1. At positive phase degree the original functional is regular
on every contributing boundary. Consequently it uses the zeroth jet of
the source, including its radial multiplier. The second derivative
in §2 must still be transferred using the regulator at the last step.
For the source at phase degree zero, the only missing terms have
support on a single charged leg or two consecutive charged legs.
This follows from the sector census in [§2 of the reference derivation](README.md#2-regulator-matching).

⟨1⟩2. For these supports [simplex.py](simplex.py) forms the individual
unprojected edge and spin jets using [exchange.py](exchange.py).
Rotate the active edges to 1 or $(1,2)$, transporting the photon
powers. For a monomial of degree $s$ multiply by $g(s-k-p-q)$
*before* deleting $a$. Add just the missing positive orders in
$\epsilon$, through second order for one edge and first for two.
This reconstructs the projected source through every order that can
meet its actual poles. In particular the gamma derivative multiplying
the constant spin coefficient is also included. No evanescent
term multiplies a finite term at this order.

⟨1⟩3. In the projected coordinates a monomial $b^i c^j d^l$ has
triangle exponents at $\epsilon=0$ of
$1+i-p,1+l-q,1+i+j-q,1+j+l-p$. The smallest five-edge exponent
is $1+\min(i+j,i+l,j+l)-p-q$. These follow by counting the powers
of $u,v$ and the zero-field determinant on the respective faces.
Sets containing all four electron times are excluded by $A=1$.
For a triangle with one additional electron the exponent increases
by at least one. With two photons and two shrinking electrons the
lower bound is $2+k-p-q$ plus the shrinking electron exponents.
The only possible equality to zero requires $k=p=q=2$. Both marks
then select both photons. The two complementary endpoint pairs
supply the product $abcd$, so after eliminating $a$ all source terms
still have positive powers of $b,c,d$. No derivative lowers one of
these powers and no higher photon pair can feed $(2,2)$. This
exceptional support condition is essential. For example $b^4d^4$
at $k=p=q=2$ would pass the triangle and five-edge tests but allow
a marginal shrinking set $a,c,u,v$. It cannot occur. All remaining
sets are forests or excluded by $A=1$. The exhaustive face test in
the replay checks the inequalities directly. `angular_pole` retains all monomials where a
displayed exponent is nonpositive. This selection can only shrink
as any of $i,j,l$ increases (`regular_up`, `all_faces`).
Use it only for positive-order corrections, never for the constant
jet.

⟨1⟩4. At $j=0$ in phase degree, set $e=k+1-p$, $f=k+1-q$.
A scalar stream entry with degrees $(0,i,j,l)$ has the requisite
electron factorials. Multiply by $(e-1)!(f-1)!$ and the inverse gamma
ratio

$$
 \frac{\Gamma(1+3\epsilon)}{\Gamma(i+j+l-k-p-q+3\epsilon)} .
$$

Use the gamma recurrence up to degree three, moving by multiplication
through a zero (`inverse_shift`). Contract at each stream layer in
ascending degree, then accumulate the four Laurent coefficients
(`stream_finite`). The reference sunset correction and photon
boundaries contribute to the finite rational channel alone.
[contract.inc](contract.inc) and [generate.py](generate.py) perform
these steps. The raw scalar moments may contain poles in a nonrational
channel. Every projection is interpreted in its own Laurent basis.
QED.

## 5. Why two scalar channels suffice

**Claim.** Under the [scalar layer bounds](../tables/README.md) and
[series §6](../series/README.md), no higher terms of either master are
needed by the projective method, including at the exceptional low indices.

⟨1⟩1. Write $s=i+j+l$, $H=k+2$ and let $M'=s+e+f$ be the layer
number in the scalar stream. In the decomposition
$P+QG+V\mathcal B$ supplied by those recurrences assume

$$
 \operatorname{ord}(P+Q)\ge-3,\quad
 \operatorname{ord}Q\ge-3-\eta,\quad
 \operatorname{ord}V\ge-\eta,\qquad
 \eta=[M'\le 3H-4].
$$

Here $G$ is the scalar gamma product, unrelated to the mass factor
of §1. With $e=k+1-p$, $f=k+1-q$ we have
$M'-(3H-4)=s-k-p-q$. Thus the inverse gamma ratio of §4 has a
simple zero precisely when $\eta=1$, and otherwise a nonzero constant.
Adding its valuation leaves $Q$ with at most a triple pole and $V$
regular (`admissible_periods`). The projected numerators have no
negative Laurent powers.

⟨1⟩2. Now use $G=1+8\zeta(3)\epsilon^3+O(\epsilon^4)$ and
$\mathcal B=7\zeta(3)+O(\epsilon)$. Hence the two streams of
$P+Q$ and $8\epsilon^3Q+7V$ suffice. In particular at low layer
the second stream may have a simple pole. Its value at that pole
must be retained when multiplying by the gamma zero. No independence
of periods is needed for this implication. A statement about a different
decomposition would require its own valuation bounds. QED.
