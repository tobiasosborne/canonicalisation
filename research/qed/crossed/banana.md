# The massive banana and the crossed ζ(3) multiplier

[coefficients.csv](coefficients.csv) is comma-separated ASCII with one
header and 49 data rows. Each number after $n$ is an exact fraction in
lowest terms, with a positive denominator omitted when it is one.

| Field | Meaning |
| --- | --- |
| `n` | Half the photon count, $2\le n\le50$ |
| `G_lead` | $[\epsilon^{-3}]Q=m(4)/3$ from the [mixed master](README.md) |
| `B_lead` | $[\epsilon^0]V$ from the four-mass cut |
| `X_zeta3` | $8[\epsilon^{-3}]Q+7[\epsilon^0]V$ |

These are **raw** $b^{2n}$ coefficients for the single bare ABAB pairing,
full spin trace, divided by $\Gamma(1+\epsilon)^3$. Use the
[series conventions](../series/README.md) for all prefactors.
The table excludes the adjacent pairing and counterterms.

Run `python3 -B research/qed/crossed/table.py 50` to print the table, or
pass `--check` to compare with the stored rows. Python 3.10+ suffices.
[banana.py](banana.py) evaluates every order through its integer input.
The only finite set of modes comes from the Wick and photon structure
in [modes.py](modes.py). The method uses two arc integrals and a signed
radial moment. Expanding only the three separated univariate series
leaves 92 summands independent of photon number.

[banana_checks.py](banana_checks.py) compares scalar moments with the
older dimension-dependent IBP, checks the radial derivatives and compares
the low orders with the prior crossed results. The tests include omitting
one sign of the radial integral, changing an endpoint moment and changing
one finite coefficient. An interrupted or failed check supplies no result.

## 1. Why the master orders suffice

**Claim and hypotheses.** Use the [series integral](../series/README.md)
and [momentum masters](../masters/README.md), with the cut and IBP
hypotheses of the [mixed proof](README.md). Here the cut is on all four
massive lines. Its two remaining variables range over the continued
triangle specified below. In particular assume compatibility of the
normalised cut with changes of dimension. Assume the master values and
the analytic gamma, beta and Gaussian identities used in those proofs.
The calculations are coefficientwise at fixed $n$. There is no assumption
on the growth of the weak-field series.

For a rank $k=0,1,2$ contribution at $b^{2n}$ put $d_0=2n-k>0$.
The rational coefficient of the four-mass master $N$ has at worst a
simple pole, so $V$ is regular. Here $V$ denotes the coefficient of
the **two-dimensional** banana $\mathcal B$ in the series basis.
The coefficient of $G$ has pole order at most three by the mixed proof.
These are bounds **on the projections**, independent of poles of any
intermediate elimination pivot.

⟨1⟩1. Write $s=(s_0,s_1,s_2,s_3)$ for the massive times in cyclic
order, $u,v$ for the photons as in the series calculation.
For the proof only, expand around the zero-field determinant $U_0$.
A scalar term is a monomial $s^\alpha u^a v^c$ divided by
$U_0^{2+m-\epsilon}$ with $m=k+j$, where $j$ counts increments in
the determinant expansion. By homogeneity
$|\alpha|+a+c=3m+d_0$. By affinity of both the determinant and
the marked minors in each photon time, $0\le a,c\le m$.
Write $A,B,H,C$ for the massive denominators in cyclic order.
To match the series convention here $U$ is the squared difference
between momenta on $A,C$ and $V'$ between those on $A,B$.
Thus the photon letters of the masters proof are interchanged.
With $W=A+H-B-C,\ X=B-A-V',\ Y=C-A-U$ and $Q_0=W^2-4UV'$,

$$
 P=4\det\operatorname{Gram}=(1-A)Q_0-U X^2-V'Y^2+WXY,
 \qquad P_0=-UV'(4+U+V')
$$

where $P_0$ sets all four massive variables to zero. See
**mass_cut** in [Banana.lean](Banana.lean). The four residues kill
$T,M$, and normalisation on $N$ gives its coefficient exactly by the
masters spanning reduction. Equivalently all pinches of a massive
line vanish under this cut.

⟨1⟩2. The Schwinger moment is the scalar integral in dimension
$4+2m-2\epsilon$ with all powers increased from one by the
corresponding time degrees, multiplied by $\alpha!\,a!\,c!$.
On the cut extract $[A^{\alpha_0}B^{\alpha_1}H^{\alpha_2}C^{\alpha_3}]$
of $P^{m-\epsilon}$ and integrate against
$U^{-1-a}(V')^{-1-c}dU\,dV'$ over $U,V'<0,\ -U-V'<4$.
Divide by the same triangle integral of $P_0^{-\epsilon}$ with no
photon powers, equal to $8+O(\epsilon)$. A common branch of the
noninteger power is understood. The measure ratio at zero is

$$
 \frac{1}{4^m(2)_m(3/2)_m\,m!}.
$$

Indeed successive radial integration of three orthogonalised momenta
gives the reciprocal product of gammas at $d/2,(d-1)/2,(d-2)/2$
up to dimension-independent factors, with determinant exponent
$(d-4)/2$. The $4^m$ comes from $P$.

⟨1⟩3. Select a monomial $U^i(V')^l$ of the indicated mass degree in
$(P-P_0)^j$. Put $r=m-j,\ L=a-i-r,\ K=c-l-r$.
Since $|\alpha|+i+l\le3j$, we have $D=L+K-r\ge d_0>0$
(**degree**). The triangle integral of this term, omitting the
binomial and elementary powers of $4$ and signs, is

$$
 \frac{\Gamma(-L-\epsilon)\Gamma(-K-\epsilon)
            \Gamma(1+r-\epsilon)}{\Gamma(1-D-3\epsilon)} .
$$

This follows by scaling the two negative photon squares by $-1/4$.
The denominator always has a pole. The third numerator gamma
multiplied by $\binom{m-\epsilon}{j}$ equals
$\Gamma(m+1-\epsilon)/j!$. Thus there is at most a simple pole, and
none unless $L,K\ge0$. This cancellation also covers $j>m$.

⟨1⟩4. For $L,K\ge0$, compare the integral with the formal coefficient
of $U^a(V')^c$ in the same mass residue **before** division by the
two photon powers. Its Taylor factor from $(4+U+V')^{r-\epsilon}$
is
$$
 4^{-D-\epsilon}
 \frac{\Gamma(1+r-\epsilon)}
      {L!\,K!\,\Gamma(1-D-\epsilon)} .
$$
The integer signs from $(-4)^{-L-K}$ cancel those of the first
two gamma residues. The ratio of the two gamma denominators
contributes a factor three. Hence the triangle residue is three
times the coefficient of $\epsilon^1$ in this formal Taylor
coefficient, which starts at order $\epsilon$ by ⟨1⟩3.
For $L<0$ or $K<0$ both sides vanish. Including the minus sign from
differentiating $P^{m-\epsilon}$, the $N$ residue is
$$
 \frac{-3\,\alpha!a!c!}
 {8\cdot4^m(2)_m(3/2)_m\,m!}
 [A^{\alpha_0}B^{\alpha_1}H^{\alpha_2}C^{\alpha_3}U^a(V')^c]\,
 P^m\log(P/Q_0).
$$
Expand first in the massive variables. Terms with $\log U,\log V'$
multiply the polynomial $P^m$ and cannot reach this degree. The
subtracted $\log Q_0$ likewise contributes nothing because it is a
logarithm of a homogeneous quadratic and $3m+d_0>3m$.

⟨1⟩5. The dimension shift in the series proof expresses
$N/\Gamma(1+\epsilon)^3$ as a rational function plus
$$
 \frac{32\epsilon}{3(1-\epsilon)(1-2\epsilon)(1-3\epsilon)(2-3\epsilon)}
 \mathcal B .
$$
Indeed the first three negative radial moments in dimension
$2-2\epsilon$ have respective banana coefficients
$A_1=-4/3$, $A_2=-4(1-\epsilon)A_1/(1-3\epsilon)$,
$A_3=-4(2-\epsilon)A_2/(2-3\epsilon)$.
Combine $16A_1+8A_2+A_3$ and divide by
$4(1-\epsilon)(1-2\epsilon)^2$ (**shifted_master**).
Thus the $V$ constant is $16/3$ times the $N$ residue. Every
spectator block in the series integrand carries a falling factorial
vanishing at $\epsilon=0$ and drops out of this projection by ⟨1⟩3.
For the physical terms the scalar coefficients can also be taken at
zero regulator. This step is specific to the projected coefficient.

⟨1⟩6. The gamma-normalised $T$ is exactly rational. The other
master $M$ has only a rational multiple of $G$, with leading factor
$1/(3\epsilon^3)$. By the [mixed proof](README.md) its rational
reduction coefficient is regular. Therefore $G=1+8\zeta(3)\epsilon^3+
O(\epsilon^4)$ and $\mathcal B=7\zeta(3)+O(\epsilon)$ suffice for
the entire finite period channel. Higher orders of either master
cannot re-enter through spurious poles in this scheme. These
arguments say nothing about intermediate Laurent truncations of
arbitrary IBP algorithms. QED.

## 2. Dual moments without expanding the time monomials

**Claim.** Set $\sum s_i=1$ and introduce
$x=s_1+s_2,\ y=s_2+s_3,\ r=s_2-xy,\ p=x(1-x),\ q=y(1-y)$.
In this chart $U_0=(u+q)(v+p)-r^2$. Define $H_i=(1/2)_i$ for
every integer $i$, extending by the gamma recurrence. For all
$j\in\mathbb Z$ put
$$
 M_{m,a,c}(j)=
 \frac{(-1)^{m+a+c+1} a!c! H_j H_{j-m-1}}
      {(m+1)! H_{j+a-m} H_{j+c-m}} .
$$

For a polynomial $F(x,y,r)$ use the linear functional
$$
 \frac{\Gamma(d_0)}{\pi^2}
 \int_0^1 dx\,dy\, p^{c-m-1}q^{a-m-1}\sqrt{pq}\,
 \left\langle F(x,y,\sqrt{pq}\,t)\right\rangle_{m,a,c},
 \qquad
 \langle t^{2j}\rangle=M_{m,a,c}(j),\quad
 \langle t^{2j+1}\rangle=0 .
$$
This gives $V(0)$ for the moment with photon factors $u^a v^c$
and determinant power $2+m$ in §1. The arc integrals are continued
beta moments. The radial bracket is defined by this rule, including
negative powers. In particular it is **not** ordinary integration over
the original positive-time simplex. The factors from both signs of
$t$ are already in $M$.

⟨1⟩1. Write $P=Q_0(1-Z)$, so
$Z=A+(U X^2+V'Y^2-WXY)/Q_0$ has homogeneous degree one.
For $d_0>0$ the term of degree $m+d_0$ in
$(1-Z)^m\log(1-Z)$ is
$(-1)^{m+1} m!\,\Gamma(d_0) Z^{m+d_0}/(m+d_0)!$
by differentiating the finite-product binomial at exponent $m$.
Thus §1 gives the desired highest-degree coefficient by replacing
$P^m\log(P/Q_0)$ there with
$(-1)^{m+1}m!\Gamma(d_0)Q_0^m e^Z$. The factor $16/3$ of §1
and $Q_0^m=(-4UV')^m(1-W^2/(4UV'))^m$ leave the common prefactor
$2\Gamma(d_0)\alpha!a!c!/((2)_m(3/2)_m)$, with the photon powers
to extract reduced to $a-m,c-m$.

⟨1⟩2. Define a formal Gaussian moment functional $E_L$ by
$E_L[e^{s x}]=\exp[-(s-L)^2/(4L)]$. Then
$$
 e^Z=\sqrt{1-W^2/(4UV')}\,
 E_{V'}^x E_U^y
 [\exp(A+(B-A)x+(C-A)y+Wxy)] .
$$
Indeed for $U,V'<0$ the Gaussian densities before inserting the
linear sources are proportional to $\exp(-V'p-Uq)$ with
normalisations $\sqrt{-V'/\pi},\sqrt{-U/\pi}$.
Completing the square gives the identity (**complete**).
The exponent on the right is the source for
$s=(1-x-y+xy,x-xy,xy,y-xy)$ by **chart**. Differentiating a test
monomial in the direction $(1,-1,1,-1)$ therefore differentiates
$r$ at zero.

⟨1⟩3. For any polynomial $f$ and signed integer $l$,
$$
 [L^l]E_L[f]=
 \frac{(-1)^l}{H_l}\int_0^1 p^{l-1/2}f(x)\,\frac{dx}{\pi}.
$$
To check, use $(x-1/2)^{2i}$, since odd moments vanish. On the left
the generating function is $e^{-L/4} e^{-s^2/(4L)}$, giving
$(-1)^l(2i)!/(4^{2i+l} i!(l+i)!)$ with a reciprocal negative
factorial interpreted as zero. On the right substitute $2x-1$
and apply the beta recurrence. The same zero rule follows from
the reciprocal gamma. This is also why one must keep negative
photon degrees in ⟨1⟩1.

⟨1⟩4. Expand the combined power
$(1-W^2/(4UV'))^{m+1/2}$. Its $j$th term applies
$\partial_r^{2j}$ at zero and takes $l=c+j-m,a+j-m$ respectively
in ⟨1⟩3. Multiplication by $W$ differentiates the test polynomial
because of the $\alpha!$ in ⟨1⟩1. Use
$$
 (-1/4)^j(2j)!\binom{m+1/2}{j}=H_j(-m-1/2)_j,
 \qquad
 \frac{(-m-1/2)_j}{(3/2)_m}
 =\frac{(-1)^{m+1}}2 H_{j-m-1}.
$$
Both follow directly by shifting the rising factorials.
Combining the constants gives exactly $M_{m,a,c}(j)$ and the two
arc weights claimed. QED.

## 3. Moving the determinant inside the projected functional

**Claim.** For the physical numerator with $k$ Wick pairs one may apply
§2 directly to the **deformed** determinant, taking $m=k$ and changing
the radial variable. This avoids ever constructing the polynomial
$(U_b-U_0)^j$. The assertion is a statement on formal coefficients.

⟨1⟩1. Write $E_{m,a,c}(p,q,r^2)\,dr$ as notation for the radial
functional in §2, including both powers of $p,q$ and the Jacobian
$\sqrt{pq}$, without the arc measures or $\Gamma(d_0)$. Its values on
$r^{2j}$ are $p^{j+c-m-1/2}q^{j+a-m-1/2} M_{m,a,c}(j)$.
Extend by linearity to Laurent polynomials, with odd moments zero.
On these tests define the derivative in $R=r^2$ by transposing
$(2r)^{-1}\partial_r$, thus
$\langle f,\partial_R E\rangle=-\langle \partial_r(f/(2r)),E\rangle$.
Then, with $E^+=E_{m+1,a,c}$,
$$
\begin{aligned}
 \partial_R E&=(2+m)E^+,\\
 \partial_p E&=-(2+m)(E_{m+1,a+1,c}+qE^+),\\
 \partial_q E&=-(2+m)(E_{m+1,a,c+1}+pE^+).
\end{aligned}
$$

Indeed for even tests the first derivative multiplies the preceding
moment by $1/2-j$. For $h=j-m-3/2$, the ratios of $(2+m)$ times
the three increased-index moments to $M$ are respectively
$-(h+1+a)(h+1+c)/h$, $(a+1)(h+1+c)/h$ and
$(c+1)(h+1+a)/h$. These follow from $H_{l+1}=(l+1/2)H_l$ and
give the identities (**radial**). No half-integer pivot vanishes.

⟨1⟩2. The same three derivative rules follow by differentiating
$u^a v^c/((u+q)(v+p)-R)^{2+m}$. Induct on the total number of
derivatives. Every coefficient in a simultaneous Taylor change of
$p,q,R$ is therefore projected by the corresponding derivative
of $E$. Polynomial increments in $r$ multiply these derivatives
**after** differentiation. This remains true when the increments are
formal series of positive order in $b$, since each coefficient uses
finitely many derivatives. Extract the scalar prefactor of the deformed
determinant first, which merely multiplies the result. Every resulting
coefficient before projection has the homogeneity of §1, so the scale
factor $\Gamma(2n-k)$ stays common. Equivalently one can carry the total
massive time through each deformation by scaling $b$ with that time.

⟨1⟩3. This Taylor prescription for $R$ is exactly substitution of the
**signed** $r'=\sqrt{R_b}$, with leading term $r$. To verify it,
interpolate $R_\lambda=r^2+\lambda(R_b-r^2)$. In the Taylor expansion
of $E(R_\lambda)$, differentiating by $\lambda$ gives
$(R_b-r^2)\partial_R E(R_\lambda)$. Differentiation by $r$ gives
$(\partial_r R_\lambda)\partial_R E(R_\lambda)$ by the product
rule and ⟨1⟩1. The derivative in $\lambda$ is therefore
$((R_b-r^2)/\partial_r R_\lambda)\partial_r E(R_\lambda)$.
The pullback by the invertible formal substitution $r'=\sqrt{R_\lambda}$
satisfies this same equation. Indeed differentiate its action on a
test $f(r)$ times $dr/dr'$ using the inverse substitution. This is
minus the derivative of the test times the velocity in the sense
$-\partial_r(f(R_b-r^2)/\partial_r R_\lambda)$ paired with the
pullback. This is the adjoint of the displayed equation. Both
families have the same initial value and comparison of successive
powers of $\lambda$ forces equality. Only Laurent polynomials in $r$
are needed at each order. This avoids any choice of finite part at
infinity or omission of endpoint distributions.

⟨1⟩4. The arc substitutions below are ordinary formal changes fixing
the endpoints. They act on polynomials times half-integral powers of
$x(1-x),y(1-y)$. To justify them, add auxiliary endpoint exponents
in a convergence region at the fixed Taylor order, change variables
there including the regulator factors, then continue to zero.
Endpoint exponents remain half-integral at zero, so there is no
pole that could multiply a discarded regulator factor. QED.

## 4. Uniformising the three moments

**Claim.** The two deformed arc weights and the radial moment separate
using just three one-variable coefficient calculations. The following
formulas specify every weight, including the Laurent shifts.

⟨1⟩1. Write $S_x=\sinh(bx)/b$ and similarly for other durations.
The [series determinant](../series/README.md) at total time one has
$$
 U_b=S_1[(u+q_b)(v+p_b)-R_b],\quad
 p_b=S_x S_{1-x}/S_1,\quad q_b=S_y S_{1-y}/S_1,\quad
 R_b=p_b q_b-C_b/S_1 ,
$$
$$
 C_b=\sum_i \cosh(bs_i)\prod_{l\ne i} S_{s_l}.
$$
Put $\beta=b/2,\ T=\tanh\beta$,
$A=1-2x,\ B=1-2y,\ Z=1-2x-2y+4s_2$.
These three letters now denote **arc coordinates**.
With $X=\tanh(\beta A)/T,\ Y=\tanh(\beta B)/T$ and
$P_X=(1-X^2)/(1-T^2X^2)$, define
$$
 \rho=\frac{T}{2b},\quad
 K^2=\frac{(1-T^2X^2)(1-T^2Y^2)}{1-T^2},\qquad
 \delta=T\sqrt{P_X P_Y}.
$$
Then $p_b=\rho P_X,\ q_b=\rho P_Y$ and
$dx\,dy=(T/b)^2dX\,dY/((1-T^2X^2)(1-T^2Y^2))$ with both orders
of integration reversed to $[-1,1]$.

⟨1⟩2. Direct expansion of the four hyperbolic products gives
$4 b^3 C_b=2\sinh b-\sum_i\sinh(b-2bs_i)$.
Pair the two opposite durations in this sum to get
$$
 \frac{C_b}{S_1}=
 \frac{1-(\cosh(\beta Z)-TXY\sinh(\beta Z))/K}{2b^2}.
$$
Also $1-T^2X^2Y^2=K^2(1-\delta^2)$ (**centre**).
Put $w=\beta Z-\operatorname{arctanh}(TXY)$ and
$t=r'/\sqrt{p_bq_b}$ as in §3. Since $p_b q_b=\delta^2/(4b^2)$,
$$
 2\sqrt{1-\delta^2}\cosh w=2-\delta^2+\delta^2t^2.
$$
This is **uniformise**. At the leading order $w=2br+O(b^3)$.
Set $\eta=(1-\sqrt{1-\delta^2})/(1+\sqrt{1-\delta^2})$, so that
$\eta=\delta^2(1+\eta)^2/4$. On the signed branch,
$$
 \cosh w=\frac{1+\eta^2+2\eta t^2}{1-\eta^2},\qquad
 \frac{dr}{dt}=\frac{\delta}{2b}
 \frac{1+\eta}{\sqrt{(1+\eta t^2)(1+\eta/t^2)}}.
$$
Differentiate the $\cosh$ identity using $dw/dr=2b$ and
$(1+\eta^2+2\eta t^2)^2-(1-\eta^2)^2=4\eta(t^2+\eta)(1+\eta t^2)$
(**jacobian**). The leading Jacobian is $\sqrt{pq}$.
Negative powers of $t$ in the second square root must be retained.

⟨1⟩3. The physical Wick contractions and spin exponentials of the original
integrand enter through modes
$$
 \omega\, u^a v^c b^{a+c-2k} \exp[\beta(o+lA+mB+\nu Z)] .
$$
Here $k$ counts Wick pairs and the sum includes all their possible
placements. In each marked minor the two unmarked electron edges
choose either exponential in their $\cosh$ or $S$ factor.
Multiply by the sign on the negative exponential for each $S$.
Each marked edge pair brings $1/2$ from the covariance. Homogeneity
gives the power $a+c-2k$. The four frequencies are the signed sums
of segment frequencies divided by two, using the inverse of the arc
chart in ⟨1⟩1. This is [modes.py](modes.py). The finite trace has
232 nonzero modes. It checks integral frequencies, then
[banana.py](banana.py) requires $v_0=|\nu|\le2$ and $o,l,m$ of
the same parity as $\nu$. No external photon count occurs here.

⟨1⟩4. Take the radial even part of $\exp(\nu w)$, namely
$\cosh(v_0 w)$, because the signed $w$ is odd in $t$ and the
Jacobian is even. Split off the centre
$$
 e^{\nu\operatorname{arctanh}(TXY)}
 =\frac{(1+\operatorname{sgn}(\nu)TXY)^{v_0}}
 {K^{v_0}(1-\delta^2)^{v_0/2}}.
$$
The radial series $R_j$ in $(\delta^2)^j$ therefore comes from
$$
 \frac{1+\eta}{(1-\eta)^{2v_0}}
 \left\langle
 \frac{(1-\eta^2)^{v_0}\cosh(v_0 w)}
      {\sqrt{(1+\eta t^2)(1+\eta/t^2)}}
 \right\rangle_{k,a,c}.
$$
For $v_0=0,1,2$ the polynomial numerator is $1$, $N=1+\eta^2+
2\eta t^2$ or $2N^2-(1-\eta^2)^2$ (**chebyshev**).
Expand both inverse square roots. The power $t^{2j'}$ is evaluated
by §2 even when $j'<0$. For $j>0$, substitution of $\eta$ uses
$[(\delta^2)^j]\eta^i=i\binom{2j}{j-i}/(j4^j)$ for $1\le i\le j$.
Indeed taking the formal residue after $\delta^2=4\eta/(1+\eta)^2$
gives $4^{-j}[\eta^{j-i}](1-\eta)(1+\eta)^{2j-1}$, the stated
binomial by subtraction (**lagrange_step**).

⟨1⟩5. For an integer $h$ put $B_h(s)=(1+\operatorname{sgn}(h)s)^{|h|}$.
Select degrees $d,e,f,i$ in $B_\nu(TXY), B_l(TX), B_m(TY), B_o(T)$,
respectively. The last three polynomials come from expanding the
three other exponentials as in ⟨1⟩4. Multiply their four coefficients
by $\omega\,2^{k-1-a-c}$. Discard odd $d+e$ or $d+f$ by arc symmetry.
The remaining outside factor is
$$
 b^{k+1} T^{a+c-3k-1+d+e+f+i} (1-T^2)^{2+k+(v_0-|o|)/2}.
$$
Indeed $S_1^{-2-k}=(b(1-T^2)/(2T))^{2+k}$, the arc measure
contributes $4\rho^2$ and the radial measure with photon factors
contributes $\rho^{a+c-1-2k}$. Combine these with the field power in
⟨1⟩3 and the $K$ and exponential factors.

⟨1⟩6. For degree $j$ in ⟨1⟩4, include $R_jT^{2j}$ times two arc
series. For $X$ use
$$
 L=(d+e)/2,\quad r=j+c-k,\quad h=(v_0+|l|)/2.
$$
For $Y$ replace $(e,c,l)$ by $(f,a,m)$. Each series is
$$
 \frac1\pi\int_{-1}^1
 \frac{X^{2L}(1-X^2)^{r-1/2}}{(1-T^2 X^2)^{r+1/2+h}}\,dX
 =
 \sum_{s\ge0}T^{2s}\frac{H_{L+s}H_r H_{r+h+s}}
 {H_{r+h}\,(L+s+r)!\,s!}.
$$
This follows by the binomial theorem and the continued beta
integral with argument $X^2$. The reciprocal-factorial convention
in §2 applies. Sort the two arc signatures together, and sort $a,c$
in the symmetric radial factor. Adding all equal signed weights leaves
92 summands. Nothing in this step assumes the numerator is symmetric.

⟨1⟩7. At target order $b^{2n}$ only $j\le n+2$ can enter.
Indeed the outside Laurent degree in $b$ is at least $-2k\ge-4$,
and the smallest possible power of $T$ is $-7$ (**precision**).
Keep the arc products through $n+2-j$ in $T^2$ and sum.
The recurrence for $T/b$ follows from $2T'=1-T^2$, $T(0)=0$.
Its constant is $1/2$, so the negative powers are determined
by triangular division. At fixed $k$ multiply the extracted
coefficient by $(2n-k-1)!$ from §2, then add all ranks.
This gives every $V(0)$ and proves the separated algorithm. QED.

**Verification and limits.** [Banana.lean](Banana.lean) checks the
indicated algebraic steps. Its **clear**, **truncate** and
**separated_exact** verify common-denominator convolution and the
triangular product order for arbitrary rational sequences. The
calculation uses $O(n^3)$ rational operations and $O(n^2)$ stored
coefficients for one run through $n$, excluding bit costs. There are
a fixed number of modes, $O(n)$ radial degrees per mode, and at most
a quadratic convolution per such degree. The other substitutions are
bounded by the same count. The analytic input, correspondence of the
Baikov and Schwinger representations, theorem-to-program translation
and the 49 numerical evaluations are not kernel-certified by those
lemmas. The table check recomputes them using exact rational arithmetic.
The subject is a bare period coefficient, with no inference about
large-order behaviour from these finite computations.

**A small check by hand.** At $m=a=c=0$, $M(0)=2$ and $M(1)=-2$.
Take $F=s_2^2=(xy+r)^2$, so $d_0=2$. In the two independent arcsine
moments $E[x^2]=3/8$ and $E[p]=1/8$. Thus §2 gives
$2(3/8)^2-2(1/8)^2=1/4$. The scalar IBP check includes this example.
At $m=1,a=c=0$ the endpoint-sensitive moment $M(0)=1/6$ is nonzero.
The derivative test rejects replacing that one entry by zero.
