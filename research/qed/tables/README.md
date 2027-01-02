# Scalar moments of the alternating circuit

For the single crossed graph of [series §5](../series/README.md), the C++17
header [moments.hpp](moments.hpp) returns one of two Laurent projections
at powers $-3,-2,-1,0$ of

$$
m(a,b,c,d;e,f) = \frac{a! b! c! d!}{\Gamma(1+\epsilon)^3}
X_{H-\epsilon}(a+1,b+1,c+1,d+1,e,f).
$$

There are no photon factorials, spin factors or diagram weights.
The default stream gives the rational channel $P+Q$ in the series basis
$P+QG+V\mathcal B$. Pass `qed::tables::Projection::zeta3` as a third
constructor argument for the coefficient of $\zeta(3)$ in the same four
slots. For example, at $H=2$ the unit integral has rational row
$(0,0,0,0)$ and $\zeta(3)$ row $(0,0,2,6)$. Other finite periods can
occur when $a+b+c+d+e+f \le 3H-4$.

Compile with `-std=c++17 -O3` and link with `-lgmpxx -lgmp`. A single
stream covers all photon powers for one dimension.

```cpp
#include "moments.hpp"
void example() {
    int H = 4, limit = 204;
    qed::tables::Stream t(H, limit);
    while (t.next()) {
        for (int e = 1; e < H; ++e) for (int f = 1; f < H; ++f) {
            int n = t.degree() - e - f;
            if (n < 0 || n > limit) continue;
            const auto& row = t(0, n, 0, 0, e, f);
            mpq_class finite(row[3], t.scale());
            finite.canonicalize();
        }
    }
}
```

* $H=2,3,4$, $1\le e,f < H$. Nonnegative electron indices have minimum
  zero and sum at most `limit`. The implementation accepts bounds 0–506.
  The target here is 204. All calls refer to the current layer of
  $a+b+c+d+e+f$, increasing from 2 through $\text{limit}+2(H-1)$.
* The returned `const std::array<mpz_class,4>&` is valid only until the
  next advance. The constant positive denominator `scale()` belongs to
  the stream. Its value may depend on $H$ and the requested limit.
* Bad input, missing seeds, singular pivots and inexact integer division
  throw. Discard the stream after any construction or advance failure.
  Resource exhaustion or interruption gives no completed table.

Run `bash research/qed/tables/check.sh` from the repository root.
Add `--full` to enumerate the entire degree-204 support. Both variants
run Lean and regenerate the exceptional rows with both previous bubble
algorithms. They compare both projections on all 1,176 scalar rows through
electron degree six with the full regulator-dependent reduction, replay
six rows at the upper degree modulo a prime, check reflections, Euler
scaling and dimension shifts, and test altered, repeated and missing rows.
The replay uses Python 3.10+ and the pinned Lean toolchain in addition
to the C++ dependencies.

## Why two four-term streams suffice

**Hypotheses.** Adopt the Schwinger measure, momentum routings, meromorphic
continuation, vanishing of scaleless integrals and integration by parts of
[series §§5–6](../series/README.md). Assume also Fourier inversion of the
massive lines and differentiation in their common squared mass, continued
from convergent powers. Use the unit crossed integral and gamma expansion
in [the master audit](../masters/README.md#analytic-values-and-source-audit).
We take components in that formal period basis. No linear independence of
numbers is needed. Put $h=H-\epsilon$ and $g=\Gamma(1+\epsilon)$.
Every loop uses $d^{2h}p/(\pi^h g)$. All massive powers $i+1$ include
$i!$, all massless powers are unscaled.

**Claim.** On successful completion both streams are exact under these
hypotheses and the finite exceptional data checked by
[references.py](references.py). Only the requested rational and
$\zeta(3)$ components are returned. For layers $M=a+b+c+d+e+f>3H-4$
these two components exhaust the answer through finite order, and all
poles there are rational. More precisely, the reduction supplies a
decomposition $P+QG+V\mathcal B$ with the following orders in $\epsilon$.

$$
\operatorname{ord}(P+Q)\ge-3,\qquad
\operatorname{ord} Q\ge-3-[M\le3H-4],\qquad
\operatorname{ord} V\ge-[M\le3H-4].
$$

We take $\operatorname{ord}0=+\infty$. The bounds refer to this
decomposition. Identifying the three rational functions with coefficients
from another decomposition requires a separate uniqueness argument.

⟨1⟩1. **Project the exceptional data before iterating.** For
$P+QG+V\mathcal B$ the series and master inputs give

$$
G=1+8\zeta(3)\epsilon^3-\tfrac25\pi^4\epsilon^4+O(\epsilon^5),
\qquad \mathcal B=7\zeta(3)+O(\epsilon).
$$

* ⟨2⟩1. The exceptional set is listed by the cases in ⟨1⟩3–6 below.
  Both older reductions of each row must give zero spurious term,
  pole orders of $P+Q,Q,V$ at most $3,3,0$, respectively, with one
  exception to the bounds. For crossed rows at $M\le3H-4$, allow
  $3,4,1$. Test the bounds on the **combined** rational functions.
* ⟨2⟩2. The unit row $H=2$, $e=f=1$ has $P+Q=O(\epsilon)$ and
  $(Q_{-4},Q_{-3},V_{-1},V_0)=(-1/3,-1,2/3,2)$, checked by both
  reductions. In either projection send $\zeta(3)$ to $z=0$ or $1$.
  The unit integral has finite projection $6z$ by the master audit.
  The displayed terms give $-8z+14z=6z$ already, so $2/3$ times
  the projected slope of $\mathcal B$ vanishes. This is
  `unit_projection` in [Moments.lean](Moments.lean).
* ⟨2⟩3. Thus the rational jet comes from $P+Q$, and at degree $j$
  the other jet is $8Q_{j-3}+7V_j$ (`zeta_projection`). In particular
  the possible nonrational pole is simple. No higher period can appear
  through finite order when the stronger bounds apply. The actual
  finite set is regenerated by `references.py` using the two
  [series reductions](../series/reduce.py) with their full regulator
  dependence. Its six stored coefficients per row omit the two zero
  slots in the second projection. An index $a=-1$ marks an absent
  electron.

⟨1⟩2. **Generate the gamma boundaries.** Denote the scaled tadpole by
$T_i=\Gamma(i+1-h)/g$, the sunset by $S_{ij;e}$ and the two-mass
four-line boundary by $C_{ik;e,f}$. From the gamma integrals of
series §5, with $u=e+f$,

$$
\begin{aligned}
S_{ij;e}&=
\frac{\Gamma(h-e)\Gamma(i+j+2+e-2h)
\Gamma(i+1+e-h)\Gamma(j+1+e-h)}
{g^2\Gamma(h)\Gamma(i+j+2+2e-2h)},\\
C_{ik;e,f}&=
\frac{\Gamma(h-e)\Gamma(h-f)\Gamma(u-h)
\Gamma(i+k+2+u-3h)\Gamma(i+1+u-2h)\Gamma(k+1+u-2h)}
{g^3\Gamma(e)\Gamma(f)\Gamma(h)\Gamma(i+k+2+2u-4h)}.
\end{aligned}
$$

* ⟨2⟩1. Shift each gamma of argument $n+s\epsilon$ to $1+s\epsilon$.
  The unshifted factors cancel in $T_i S_{jk;e}$ and leave $G$ in
  $C_{ik;e,f}$. Thus the former has zero $\zeta(3)$ projection and
  the latter contributes eight times its rational triple pole to the
  finite $\zeta(3)$ coefficient by ⟨1⟩1. The pole orders of both
  products are at most three. For $S$, when $e\ge H$ the two individual
  massive gamma arguments are positive at zero. When $e<H$ and both
  are nonpositive, their sum in the denominator is nonpositive too.
  For $C$ use the same sum cancellation and $e,f<H$. These are
  `tad_sunset_order` and `central_order`.
* ⟨2⟩2. Gamma recurrence gives $T_i=(i-h)T_{i-1}$, the ratio
  $S_{00;e}/S_{00;e-1}=-(e+1-2h)/(2(1+2e-2h))$ for $e>1$, and

  $$
  \frac{S_{ij;e}}{S_{i-1,j;e}}=
  \frac{(i+j+1+e-2h)(i+e-h)}{i+j+1+2e-2h},
  \quad
  \frac{C_{ik;e,f}}{C_{i-1,k;e,f}}=
  \frac{(i+k+1+u-3h)(i+u-2h)}{i+k+1+2u-4h}.
  $$

  Use reflection to raise the larger index, reading the previous
  diagonal neighbour before overwriting it. At layer $M$ start
  $T_0 S_{jk;e}$ with $j+k+e=M$ and advance every older tadpole.
  The resulting table contains $T_{M-j-k-e} S_{jk;e}$. Only $k=0$
  is required for $e\ge H$. The centre pinch needs $i+k+u=M+2$.
* ⟨2⟩3. These ratios may contain zeros or poles at zero. `Germ` factors
  each pure $s\epsilon$ as a shift of the order times $s$. It retains
  four Taylor terms relative to the leading power. All remaining
  divisors are units, so these four terms stay exact. Only after the
  gamma product is complete does ⟨2⟩1 permit projection to fixed slots.

⟨1⟩3. **Start the bubble calculation at zero photon power.** With
$t=p^2$, put
$B_{mn}(t)=m!n!\int d^{2h}x/(\pi^h g)
[(1+x^2)^{m+1}(1+(x-p)^2)^{n+1}]^{-1}$ and

$$
U_e(m,n,r)=\int\frac{d^{2h}p}{\pi^h g}\ t^{-e} B_{mn}(t)B_{r0}(t).
$$

At $e=0$ this is the symmetric four-mass integral $I(m,n,r,0)$.
It will suffice to know four families $L_j(M)=I(M-j,1^j,0^{3-j})$
for $0\le j\le\min(3,M)$.

* ⟨2⟩1. In Fourier space
  $I(i_1,\ldots,i_4)=
  \int_0^\infty z^{h-1}\prod_\ell F_{i_\ell}(z)\,dz/(\Gamma(h)g^3)$
  with $F_i(z)=\int_0^\infty s^{i-h}e^{-s-z/s}ds$.
  Indeed the four Gaussian transforms give these factors at
  $z=|x|^2/4$, and the radial measure with the momentum-conservation
  delta function gives $z^{h-1}dz/\Gamma(h)$. Equivalently integrating
  $z$ first gives the graph determinant
  $(\prod s_i)(\sum 1/s_i)$. A total $s$ derivative gives
  $F_m=(m-h)F_{m-1}+zF_{m-2}$. Replace $zF_r$ in the second term.
  For $m\ge2$,

  $$
  U_0(m,n,r)=(m-h)U_0(m-1,n,r)+U_0(m-2,n,r+2)
       -(r+2-h)U_0(m-2,n,r+1).
  $$

  The layer $M=m+n+r$ drops by one or $m+n$ decreases on the
  current layer. Likewise for $n\ge2$. Otherwise use $L_{m+n}(M)$.
  See `transfer` and `massive_indices`.
* ⟨2⟩2. A negative derivative in the common squared mass raises the
  massive indices one at a time with coefficient one, by the factorial
  convention. Scaling the three loop momenta gives the factor
  $M+3-3h$ when acting on total $M-1$. Write $R_j=L_j(M-1)$.
  When a unit index is raised to two use ⟨2⟩1 on that pair and
  $r=M-1-j$. This gives, omitting factors with zero prefactor,

  $$
  W_j=(M+3-3h-j(2-h))R_j+j(M+1-j-h)R_{j-1}
     =L_j+(3-j)L_{j+1}+jL_{j-1}.
  $$

* ⟨2⟩3. The four equations are singular. The combination with weights
  $(1,-1,-1,1)$ at **the next layer** eliminates every unknown there.
  Consequently $K(L)=0$, where

  $$
  K(a,b,c,d)=(3-2h)a+(4h-3M-2)b+(2M-2h-3)c+(M-2)d.
  $$

  Set $x=W_0$, $y=(W_1-x)/2$, $z=W_2-y$. The first three
  equations force $L=(x,0,y,z)+t(-3,1,1,-3)$. Therefore
  $t=K(x,0,y,z)/(4M+8-8h)$. For $M>6$ the divisor is a unit
  since $H\le4$. Use the exact exceptional set through $M=6$.
  See `left_null`, `massive_solve` and `massive_regular`.

⟨1⟩4. **Fill the positive photon powers.** Abbreviate
$P_e(m,r)=U_e(m,0,r)$ and
$\Delta_e(m,r)=P_e(m,r)-U_e(m-1,1,r)$ for $m\ge1$.
These $P_e$ are unrelated to the rational master coefficient $P$.

* ⟨2⟩1. Start $P_0$ with ⟨1⟩3. The radial integral of the derivative
  of $t^{h-e}(t+4)B_{00}^2$ from series §5 gives

  $$
  4(h-e-1) P_e(0,0)=(e+3-3h)P_{e-1}(0,0)-4T_1 S_{00;e}.
  $$

  Use the exact exceptional value at $e=H-1$. Reflection gives
  $P_e(0,r)=P_e(r,0)$.
* ⟨2⟩2. The two fixed-momentum derivatives in series §5, in the present
  normalisation, give

  $$
  2B_{m+1,n}+(t+2)B_{m,n+1}
  =(2m+n+3-2h) B_{mn}+mB_{m-1,n+1}+[m=0]T_{n+1}
  $$

  and its reflection in $m,n$. A zero coefficient suppresses a
  negative index. For $m\ge2$ apply these equations at $(m-1,0)$
  and subtract to get $t(B_{m,0}-B_{m-1,1})$. Integrate against
  $t^{-e-1} B_{r0}$, then use the reflected equation itself with
  $t^{-e} B_{r0}$. This yields

  $$
  \begin{aligned}
  \Delta_e(m,r)&=T_m S_{r0;e+1}-
      (m-1)(2P_{e+1}(m-1,r)-\Delta_{e+1}(m-1,r)),\\
  4P_e(m,r)&=(m+2-2h)P_e(m-1,r)+T_m S_{r0;e}
       -P_{e-1}(m,r)+2\Delta_e(m,r).
  \end{aligned}
  $$

  At $m=1$ the second equation still holds and $\Delta=0$ by
  reflection. At $M=m+r+e$, the higher photon power in the first
  equation uses the same layer with a smaller $m$. Compute $r=0$
  first. The first tadpole term there uses $T_m=(m-h)T_{m-1}$
  on the layer-$M$ table of ⟨1⟩2. No $e>M$ is needed.
  See `bubble_anchor` and `anchor_indices`.
* ⟨2⟩3. For $1\le e<H$ and $n>0$ the first IBP at $(m,n-1)$ gives

  $$
  \begin{aligned}
  2U_e(m,n,r)={}&(2m+n+2-2h)U_e(m,n-1,r)
     +mU_e(m-1,n,r)+[m=0]T_n S_{r0;e}\\
    &-2U_e(m+1,n-1,r)-U_{e-1}(m,n,r).
  \end{aligned}
  $$

  Among the bubble dependencies only the penultimate term stays
  on layer $M=m+n+r+e$, with smaller $n$ (`bubble_indices`). The
  tadpole product is available by ⟨1⟩2. Start each row at $n=0$
  with ⟨2⟩2.

⟨1⟩5. **Compute adjacent pinches.** Write $A(i,j,k;e,f)$ for the
scaled adjacent integral in series §5 with central power $j+1$,
leaf powers $i+1,k+1$, and photons $e,f$ respectively. Use layer
$M=i+j+k+e+f-1$.

* ⟨2⟩1. The leaf derivative of series §5 after factorial scaling
  (`adjacent_scale`) is

  $$
  (2h-2e-i-1)A=A(i+1,j,k;e-1,f)-
  \begin{cases}
  j A(i+1,j-1,k;e,f)&j>0,\\
  C_{i+1,k;e,f}&j=0.
  \end{cases}
  $$

  At $e=1$ the first term is $T_{i+1} S_{jk;f}$, from ⟨1⟩2
  using one tadpole increment. Otherwise it uses smaller $e+f$.
  The second term uses the same layer with smaller $j$ or the centre
  boundary already computed there.
* ⟨2⟩2. If the pivot vanishes at $\epsilon=0$ exchange $(i,e)$ and
  $(k,f)$. If both vanish and $j>0$, differentiate the common mass
  as in ⟨1⟩3 on $A(i,j-1,k;e,f)$. It gives

  $$
  A=(M+3-3h)A(i,j-1,k;e,f)-
     A(i+1,j-1,k;e,f)-A(i,j-1,k+1;e,f).
  $$

  The first value lies in the preceding layer at the same $(i,k)$,
  and the other two have smaller $j$ in this layer. When $j=0$ both
  zero pivots require $i=2(H-e)-1$, $k=2(H-f)-1$, at most five.
  Take exactly these rows from ⟨1⟩1. See `pinch_indices` and
  `adjacent_exception`.

⟨1⟩6. **Close the crossed triangle.** Move a zero electron index
to the first slot using one of $(a,b,c,d),(b,a,d,c),(c,d,a,b),(d,c,b,a)$.
These are the reflections and half turn preserving photon labels
in the series routing. Write $X_{ef}(b,c,d)=m(0,b,c,d;e,f)$.
The permutation exchanging $b,d$ must exchange $e,f$ too.

* ⟨2⟩1. Scale the crossed triangle IBP of series §5 by $b!c!d!$
  (`triangle_scale`). Cancelling a unit massive line produces a pinch
  of coefficient one, even when its index in this notation is zero.
  The result is

  $$
  \begin{aligned}
  (2h-2f-b-c-2)X_{ef}(b,c,d)={}&
  X_{e,f-1}(b+1,c,d)+X_{e,f-1}(b,c+1,d)\\
  &-A(b+1,c,d;e,f)\\
  &-\begin{cases}
    d X_{ef}(b,c+1,d-1)&d>0,\\
    A(c+1,b,0;e,f)&d=0 .
    \end{cases}
  \end{aligned}
  $$

  At $f=1$ use $X_{e0}(b,c,d)=U_e(b,c,d)$ from ⟨1⟩4. This follows
  by grouping the pairs $(b,c)$ and $(0,d)$ with their shared momentum.
* ⟨2⟩2. When the pivot vanishes at zero, exchange $b,d$ and $e,f$.
  If both vanish, necessarily
  $b=2(H-f)-2-c$, $d=2(H-e)-2-c$, with all three indices at most
  four. The nonnegative solutions are exactly the crossed seeds of
  ⟨1⟩1 (`crossed_exception`). A regular pivot is essential.
  Multiplication by $-2\epsilon$ erases any change in the finite
  slot of a four-term jet.
* ⟨2⟩3. Within $M=b+c+d+e+f$, raise $e+f$ first and then $b+d$.
  The first two terms lower $e+f$, the last recursive term lowers
  $b+d$. If the orientation was exchanged, undo that exchange on
  the last term before reading it from the current pair. The rank
  $(M+1)(e+f)+b+d$ strictly decreases along every recursive edge
  (`orient_preserves`, `photon_children`, `same_photon`). With the
  bubble and adjacent boundaries given, `reduce_exact` and
  `reduce_unique` prove the executable Lean recurrence returns
  precisely the unique solution of the undivided identities.

⟨1⟩7. **Truncate, store and check.** All operations after ⟨1⟩1–2
are linear combinations and divisions with regular pivots, by
⟨1⟩3–6. Apply these operations to each of $P+Q,Q,V$ separately
before projecting. The gamma boundaries in ⟨1⟩2 have orders at least
$-3,-3,0$ respectively, because only $C$ carries $G$ and neither
contains $\mathcal B$. All non-crossed seeds satisfy the same bounds
by ⟨1⟩1. A sum cannot decrease the minimum order and division by a
unit preserves it, so induction in the orders of ⟨1⟩3–5 gives these
bounds for the bubble and adjacent boundaries. In ⟨1⟩6 a crossed
seed can have the weaker bounds, but now the total $M$ never changes.
The rank descent in ⟨1⟩6 therefore proves the claimed layer-dependent
orders. `regular_order` and `crossed_order` prove this last induction
directly on Laurent coefficients. They assume each channel has some
finite lower bound, as guaranteed by meromorphicity. At
$(\text{base},\text{loss})=(-3,0),(-3,1),(0,1)$ the three instances
give the respective bounds.

For example, factor out the common proper-time scale. Its gamma
factor is $\Gamma(M+4-3h)$ because the total power is $M+4$
and there are three loops. In the **normalised** angular calculation
multiply the moment by $\Gamma(1+3\epsilon)/\Gamma(M+4-3h)$.
This rational function has a simple zero precisely at $M\le3H-4$.
There the shift raises both weakened bounds by one
(`inverse_scale_zero`). The remaining regular rational unit cannot
lower them. Thus the rational and $\zeta(3)$ components exhaust
this normalised angular integral through finite order even on the
low layers. Retain the extra gamma factor separately when changing
normalisations, since its Taylor coefficients can multiply poles.
The stream supplies the moments **before** this division.

* ⟨2⟩1. Multiply by $\epsilon^3$. For a pivot $p+q\epsilon$ with
  $p\ne0$, solve $p x_i=y_i-qx_{i-1}$ in increasing order for
  $i=0,\ldots,3$ with $x_{-1}=0$. This recovers every coefficient
  independently of the unknown tail. `solve_exact`, `lin_exact`,
  `jet_tail` and `clear_scale` verify this over the rationals. A
  common integer denominator can therefore be used so long as every
  division is exact.
* ⟨2⟩2. Put $D=\text{limit}+2(H-1)$, $L(n)=\mathrm{lcm}(1,\ldots,n)$.
  With $s=\max(D+16,27)$, the public scale is $2^{2D+32}L(s)^3$.
  The floor includes $27$ and $25$ even on the smallest layers, since the
  $H=4$ seeds can require factors $3^7$ and $5^4$. The high photon anchors,
  high photon tadpole products and intermediate gamma shifts use
  $2^{2D+32} L(2s)^5$. The latter is a multiple of the former.
  These are allocation choices. All downscalings, integer solves and
  seed denominators have exact divisibility checks. Sufficiency is
  tested at the reported bounds. No general divisibility theorem for
  other bounds is assumed.
* ⟨2⟩3. The fixed number of tables consists of triangular layers
  with at most $\binom{M+2}2$ entries each, plus linear edges. At
  layer $M$ the auxiliary photon powers up to $M$ fit in this count
  since $m+r+e=M$ in ⟨1⟩4 and $j+e\le M$ for the high power boundary
  with $k=0$. Each cell has bounded arithmetic work in the number of
  integer operations. The two most recent layers suffice by the
  index inequalities in ⟨1⟩3–6. Thus there are $O(D^3)$ operations
  and $O(D^2)$ live jets, counting arbitrary-precision integers as
  units. For $a=0$ the requested support per projection has
  $(H-1)^2\binom{\text{limit}+3}3$ rows by summing the triangular
  electron slices. The other zero placements use ⟨1⟩6. The increasing
  layer sweep supplies all of them once at their required degree. QED.

## Checks independent of the forward recurrence

**Claim.** With the same analytic hypotheses, multiplication by the
routed determinant gives a cross-dimension check even on a row with
three positive electron indices. It only needs public moment rows.

⟨1⟩1. Use electron times $a,b,c,d$ and photon times $u,v$ in the
order of [series §5](../series/README.md). The Gaussian matrix has
diagonal $(a+b+u,c+d+u,b+c+v)$ and off-diagonal entries $-u,-b,-c$
in the upper triangle. Its determinant is

$$
U=(a+b+c+d)uv+(a+b)(c+d)v+(a+d)(b+c)u+abc+abd+acd+bcd
$$

by `determinant`. Multiply $U^{-h-1}$ by these sixteen monomials
to recover $U^{-h}$. Each selected electron time increments its
index with unit weight. A selected photon increments its index with
weight equal to the old power because the Schwinger measure contains
the inverse photon gamma. The loop normaliser $g$ is the same in
both dimensions.

⟨1⟩2. Starting at a zero first electron, the increment there is
either zero or one. Eliminate a one with the same mass derivative
as in the main proof. In half-dimension $h+1$ it equals the
unraised moment times $M'+4-3(h+1)$, minus the three other raises,
where $M'$ is the total before that electron is raised. See
`remove_first`. If the original row had degree $M$, all required
moments thus have first index zero and degree $M+2$ or $M+3$ in
the upper dimension. At most three new electron powers or one
new power on each photon occur. QED.

[dimension.hpp](dimension.hpp) checks the identity at every lower
photon pair, $H=2,3$, and every electron sum $0\le n\le\text{limit}-3$,
with $(a,b,c,d)=(0,\lfloor n/5\rfloor,\lfloor n/3\rfloor,
n-\lfloor n/5\rfloor-\lfloor n/3\rfloor)$ now denoting indices.
It cross-multiplies the two scales. This test couples all three
dimensions and exercises both photon normalisations.

[check.cpp](check.cpp) checks the $b,d$ reflection **with** its photon
swap on every generated public row with $a=0$. It also checks rotations
on rows with another zero and the four-term mass derivative on every
$(0,b,c,0)$ where all raised rows are available. The latter uses only
the public interface and the preceding layer. A changed sign in a
pinch need not be visible in a pole alone.
[checks.py](checks.py) requires all four coefficients, rejects an altered
finite part, a duplicate and a missing row, and compares
[seeds.inc](seeds.inc) byte for byte with the regenerated data.

[modular.py](modular.py) runs the old
[mixed-dimension bubble reduction](../series/mixed.py) in a separate
Python process with truncated Laurent arithmetic modulo $1\,000\,000\,007$.
For each dimension it compares $(0,n-c,c,0;H-1,1)$ at $c=0,\lfloor n/3\rfloor$
for the upper electron sum $n$. It tracks the first unknown exponent even
after leading cancellation, requires invertible constant divisors after
removing powers of $\epsilon$, and rejects insufficient precision. These
are sample congruences. They cannot establish equality over $\mathbb Q$.
The slow exact and modular comparisons share the triangle identity and
master inputs with the stream. Their Feynman-parameter reduction of the
two bubbles avoids the Bessel solve and difference recursion entirely.

**Proof boundary.** Lean checks the stated algebra, pole and index
inequalities and the recursive crossed algorithm under supplied local
identities. It does not derive the analytic identities, prove the
exceptional evaluations in the kernel, verify the C++ layout or
Python implementation, or certify every output number. The table
supplies scalar integrals only. Applying the exchange source, its
boundaries and on-shell matching are separate calculations.

## Degree 204 replay

[replay.txt](replay.txt) is the unedited output of one end-to-end run at
00:51:49 UTC on 2 January 2027. The sources were a clean export of `8f259f3`,
and this directory's programs have not changed since. The run took
**89 seconds** of wall time and 90 of user time, with a peak of 603 MiB, on
an Intel Core i7-1365U with 30 GiB of RAM. The machine was shared. This is
a feasibility measurement, with no speed comparison. From this directory use
`/usr/bin/time -v bash check.sh --full`. The run used g++ 13.3.0
(`-std=c++17 -O3 -Wall -Wextra -Werror -pedantic`), GMP 6.3.0
(`-lgmpxx -lgmp`), Lean 4.37.1 with one thread and Python 3.12.3.
The script runs the stages sequentially at nice level 12.

| Half-dimension at zero | Public rows per projection | Photon pairs |
| ---: | ---: | ---: |
| 2 | 1,456,935 | 1 |
| 3 | 5,827,740 | 4 |
| 4 | 13,112,415 | 9 |

Both projections together visit 40,794,180 public rows. [check.cpp](check.cpp)
counts them as it looks up each one with $a=0$, and requires the total
$(H-1)^2\binom{207}{3}$ for each half-dimension $H$ and projection. The
stream also computes auxiliary and out-of-support cells to complete
the active layers. The measurement includes compiling the checker,
Lean, generation, consistency tests, 1,010 cross-dimension identities
per projection, the exact low-index comparisons and the modular replay.
The 109-row seed file occupies 8,480 bytes. The other moments are
regenerated and consumed in memory. There is no stored per-row
certificate or kernel proof of those individual values.
