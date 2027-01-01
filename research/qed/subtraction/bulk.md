# Evaluating the four-dimensional finite part by one rational change of variables

The [arc prescription](arcs.md) leaves a finite part at exactly four
dimensions. This calculation integrates its photon and electron times.
It shares the heat kernel and unintegrated moments with [series](../series/README.md).
It does not use a three-loop master integral, a dimension-dependent
reduction, a fitted recurrence or numerical reconstruction. The
calculation is intended as an independent **integral** check at low orders.
For the same constant through 100 photons use the
[logistic moments](../crossed/bulk/README.md). The two share the heat
kernel but integrate the photons, centre and arcs in different variables.

Run `python3 -B research/qed/subtraction/bulk.py 2`. It returns the
arc finite part in the basis $1,\zeta(2),\zeta(3)$ and the raw dimensional
answer as double pole, simple pole, rational finite part, $\zeta(3)$
multiplier. At four photons the two rational contributions to the
arc answer are $197491/180$ and $-3064/27$. The latter comes from the
edges in §2. The result is
$$
 \frac{531193}{540}+\frac{416}{15}\zeta(2)-\frac{38257}{40}\zeta(3).
$$
Adding $72896/405-416\zeta(2)/15$ from the local conversion gives
$1885163/1620-38257\zeta(3)/40$ in the true dimensional scheme.

**Hypotheses and claim.** Adopt the inputs of [the local proof](README.md)
and [arcs](arcs.md), including the exact rooted determinant and spin
moments. Use beta integrals and ordinary calculus with convergent
power series and endpoint expansions. Work at fixed $n\ge2$.
The steps below reduce the integral to rational functions and
polylogarithms of one real variable. If the explicit support and
cancellation checks of `3–4 succeed, the algorithm computes the
arc finite part exactly. The checks are sufficient conditions.
There is no assertion that every possible multiplicity passes them
or fits the implementation's resources.

## 1. Expose one odds ratio

⟨1⟩1. Use [moments.py](../series/moments.py) `expand("X",n)` without
folding, retaining only zero spectator blocks. The input is a sum of
monomials with rational weights
$$
 \frac{a^{i}b^{j}c^{k}t^{l}u^p v^q}{U_0^{2+h}}.
$$
Here $u,v$ are photons, $i,j,k,l$ are electron powers, and $h$
is an integer shift. Use $a+b+c+t=1$ after the overall scale
integral. If the integer rank is
$$
 K=2n+3h-(i+j+k+l+p+q),
$$
the scale contributes $\Gamma(2n-K)$. This follows by homogeneity
from the six measures, $\deg U_0=3$ and the rank of the Wick pairing.
A marked minor or determinant increment contributes at most one power
of either photon, so $p,q\le h$.

⟨1⟩2. Put $x=a+b$, $y=b+c$, $B=x(1-x)$, $L=y(1-y)$,
$\delta=b-xy$. Then $U_0=(u+B)(v+L)-\delta^2$ by `wedge`
in [Bulk.lean](Bulk.lean). The Jacobian of $x,y,b$ has absolute
value one. Integrate $\delta>0,\ x<y$ and multiply by four.
Exchanging $a,c$ and the photons exchanges $x,y$ and preserves
$\delta$. Reversing $a,b,c,t$ to $t,c,b,a$ sends $x$ to $1-x$
and preserves $y$, reversing $\delta$. These maps generate the
reflections and exchanges needed, up to simultaneous complementation.
They preserve the regulator $W^\rho=(BL)^\rho$.
For the spin trace, reversing the circuit transposes the gamma word
and reverses the orientation of its phase. Charge conjugation takes
the transposed gammas to their negatives, and the transpose of the
bivector changes its sign. Thus reversal is equivalent to reversing
the field and all oriented edges. The coefficient is even and the
photon metrics are unchanged. This argument applies to the whole sum.

⟨1⟩3. In this wedge let
$$
 X=\frac{x}{1-x},\quad Y=\frac{y}{1-y},\quad R=X/Y,\quad
 \delta=x(1-y)s,\qquad 0<R,s<1,\quad 0<Y<\infty .
$$
The simplex interval $xy<b<x$ gives exactly the displayed limits.
We have $dx\,dy\,db=BL\,x(1-y)(dR/R)(dY/Y)ds$ and
$\delta^2/(BL)=Rs^2$. Multiplying all four times by $(1+RY)(1+Y)$
gives
$$
 RY(1-s),\quad RY(Y+s),\quad Y(1-Rs),\quad 1+RYs
$$
respectively (`numerators`). Expand the denominator to order
$m=0,1,\ldots$ in $\delta^2/((u+B)(v+L))$. At $R<1$ this ratio is
uniformly less than one for fixed $R$. Integrate each photon by
a beta integral. The factor at order $m$ is
$$
 P_m=\frac{p!q!(m+h-p)!(m+h-q)!}{(h+1)!\,m!\,(m+h+1)!}
$$
times $R^m s^{2m}B^{p-h-1} L^{q-h-1}$. The powers of $B,L$
from the measure have yet to be multiplied in.

⟨1⟩4. Define $w=i+j+k+l+1$, $U=p-h,\ V=q-h$,
$\alpha=w+2U,\ \beta=w+2V$. Expand the four numerators of ⟨1⟩3
choosing respectively powers $e,f,g,o$ of $-s,Y,-Rs,RYs$ within
their parentheses. This gives
$$
 A=w+U+V+f+o-l,\qquad r=w+U+g-k+o-l,\qquad
 I=e+j-f+g+o.
$$
Integrating $s$ gives the following elementary family, with signed
binomial weights omitted:
$$
 \int_0^1\frac{dR}R\sum_{m\ge0}\frac{P_m R^{m+r}}{2m+I+1}
 \int_0^\infty \frac{dY}Y\,
 \frac{Y^A}{(1+RY)^\alpha(1+Y)^\beta}
 \left(\frac{R Y^2}{(1+RY)^2(1+Y)^2}\right)^\rho .
 \tag{1}
$$
[bulk.py](bulk.py) `source` groups equal integer exponents after
the first two factors and again after the third, according to
`stages`. In each group only the coefficient sum enters later factors.

* ⟨2⟩1. $\alpha,\beta>0$ by the rank bound and $p,q\le h$.
  Set $d=r+\beta-A$. The minima of $r,d$ are
  $i+j+1+U,i+l+1+V$ from the two triangles. Their sum is positive
  since excluding $c$ the parent power count gives
  $i+j+l+p+q\ge2h-1$. The minima of $A$ and $\alpha+\beta-A$
  are $i+j+k+1+U+V$ and $i+k+l+1+U+V$, nonnegative by the
  other two parent bounds in [§1](README.md). Every shift is checked.
* ⟨2⟩2. Keep $R$ bounded away from 1 while splitting the finite
  numerators. Near 1 each original monomial before that split is
  integrable with a power margin except for the two possible $Y$
  endpoints. Indeed the only new coincidence at $R=s=1$ has
  $a=c=u=v=0$, a strictly positive margin in the mask census.
  More explicitly, on $1/2<R<1$ the four parenthesised factors
  in ⟨1⟩3 retain $(1-s)^i(1-Rs)^k$ as a common factor. The photon
  coefficients grow as $O((m+1)^{h-p-q-1})$. Integration in $s,R$
  of $R^m s^{2m}(1-s)^i(1-Rs)^k$ gains
  $O((m+1)^{-2-i-k})$ by $1-Rs\le(1-R)+(1-s)$.
  The strict count $i+k+p+q>h-2$ suffices for summability.
  The remaining $Y$ weights are uniform there after subtracting their
  endpoint constants. Their derivatives in $\rho$ cost integrable
  logarithms. Hence one can take the common upper cutoff away after
  reassembling the sum, using the constant term of each integral.
  Separate terms at this cutoff need not themselves be integrable.

## 2. Take the Laurent constant before the last integral

⟨1⟩1. **Subtract the $R=0$ edge.** It can occur only for $m=0$ with
$r=0$ or $d=0$ (`bounds`). For $r=0$ subtract
$Y^A/(1+Y)^\beta$ with the same regulator inside (1). Here
$\beta=A+d$ with $d>0$. For $d=0$ reflect
$(X,Y)\mapsto(1/Y,1/X)$, which exchanges $\alpha,\beta$ and
$r,d$ and replaces $A$ by $\alpha+\beta-A$ (`reflect`).
In either case denote the subtracted density by
$Y^B/(1+Y)^{B+K}$, $K>0$. Its Laurent constant after both integrals
is
$$
 [\rho^0]\frac{\mathrm B(B+2\rho,K)}{\rho} =
 \begin{cases}
 H_{K-1}^2+H_{K-1}^{(2)}, & B=0,\\
 2\mathrm B(B,K)(H_{B-1}-H_{B+K-1}), & B>0 .
 \end{cases}
$$
Indeed $0<X<Y$ and the regulated $X$ integral equals
$Y^\rho/\rho$ up to the integral of
$X^{\rho-1}[(1+X)^{-2\rho}-1]$.
This error is $O(\rho Y)$ at zero and grows at most like
$O(\rho(1+Y^\eta))$ at infinity for fixed small $\eta>0$ and
sufficiently small positive $\rho$. The decaying $Y$ integral
makes the error vanish. Expand the finite beta product (`edgeJet`).
The weight $P_0/(I+1)$ multiplies both subtraction and restoration.

⟨1⟩2. **Control $R=0$ after subtraction.** With $R$ small, split
$Y\in(0,1),(1,1/R),(1/R,\infty)$. In the first interval the
unregulated density is bounded by $R^{r+m}Y^A$ and in the last by
$R^{d+m}(RY)^{A-\alpha-\beta}$. In the middle use
$R^{r+m}Y^{A-\beta}$, interpolating the powers $r+m,d+m$.
When $r=m=0$ the difference with the edge gains
$\min(RY,1)$, giving a positive margin in the first two intervals
since $d>0$. The reflected case uses the same estimates.
In the first and last intervals subtract the $Y$ endpoint value if
the corresponding exponent vanishes. The remainder gains respectively
$Y$ or $(RY)^{-1}$ by smoothness of the rational factors, with
the same $R$ margins. Small regulator powers and their logarithms
preserve slightly smaller margins. Thus only the explicit endpoint
poles remain. A fixed positive lower cutoff on $R$ may be removed
after taking the Laurent constant of the subtracted family.

⟨1⟩3. **Endpoint logs.** At fixed $R$ put
$F=Y^A/(1+RY)^\alpha(1+Y)^\beta$ with endpoint limits $c_0,c_\infty$.
Take the ordinary constant of $\int_\delta^{1/\delta} F\,dY/Y$ at
$\delta=0$, then add
$$
 (c_0-c_\infty)\log R/2.
$$
This is the Laurent constant since $W$ is asymptotic to $RY^2$
at zero and $1/(RY^2)$ at infinity (`endpoints`).
For the removed edge the corresponding ordinary constant is
$\mathrm B(B,K)$ or $-H_{K-1}$ for $B=0$. Its log correction
is $[B=0]\log R/2$. Apply those rules **also** to the reflected
edge in its own variable. The Laurent constant is invariant under
the change of variable because the regulator is preserved.

⟨1⟩4. **Rational integration.** The proper part of $F$ has only the
two poles $-1,-1/R$. Expand at them by the binomial theorem.
At $-1$ the coefficient of $(1+Y)^{-i}$ is the sum over
$k+m=\beta-i$ of
$$
 (-1)^{A-k+m}\binom Ak\binom{\alpha+m-1}m
 R^m(1-R)^{-\alpha-m}.
$$
At $-1/R$ use $k+m=\alpha-i$ and
$(-1)^{A-k+\beta}\binom Ak\binom{\beta+m-1}m R^{\beta-A}
(1-R)^{-\beta-m}$. Terms with $k>A$ vanish. The ordinary constant
for $(1+zY)^{-i}$ is $-H_{i-1}-\log z$, first by direct integration
for $i=1$, then by taking differences (`arcShift`).
The possible polynomial part is constant and contributes zero.
This proves `arc` and `collapse`.

## 3. Sum the photon index

⟨1⟩1. For $z=2m$, the remaining rational factor is
$$
 \frac{p!q!\,2^{q+1}}{(h+1)!\,2^{h-p}}
 \frac{\prod_{i=1}^{h-p}(z+2i)}
 {(z+I+1)\prod_{i=h-q+1}^{h+1}(z+2i)}.
$$
Divide successively by the linear factors, using the convolution
proof `division` for polynomial quotient and remainder. For a
simple pole divided by another distinct linear factor take the
difference of the reciprocals over their shift difference.
Only the final factor $z+I+1$ can give a double pole (`twoPoles`).
These operations produce `partial` with no numerical sampling.

⟨1⟩2. Put $L=\sqrt R$. Sum $(2m)^j R^m$ by applying
$(2R\partial_R)^j$ to $1/(1-R)$ (`radial`).
For a pole of order $k=1,2$ and shift $s>0$ use
$$
 \sum_{m\ge0}\frac{R^m}{(2m+s)^k}
 =L^{-s}\left[\frac{\operatorname{Li}_k(L)+(-1)^s
 \operatorname{Li}_k(-L)}2
 -\sum_{\substack{0<i<s\\i\equiv s\bmod 2}}\frac{L^i}{i^k}\right].
$$
This is the defining series with the opposite parity suppressed
(`parity`). Include $dR/R=2\,dL/L$ and $\log R=2\log L$.

⟨1⟩3. **Split linear factors.** For $L^p/(1-L^2)^h$ first expand
at zero, keeping negative powers, and at infinity retaining all
nonnegative powers. At $L=1$ the coefficient of $(1-L)^{j-h}$
for $0\le j<h$ is
$$
 \sum_{k=0}^j(-1)^k\binom pk\binom{h+j-k-1}{j-k}2^{k-h-j}
$$
by expanding $L^p/(1+L)^h$. At $-1$ multiply by $(-1)^p$.
The residual rational function has no pole and vanishes at infinity.
This proves `decompose` in [periods.py](periods.py). Collect equal
powers including both signs of each polylogarithm. The code rejects
any surviving dilogarithm here. Every accepted term thus has one
linear power and a product of at most two logarithms.

## 4. Integrate the remaining logarithms

⟨1⟩1. Use $L,1-L,1+L$ as bases. For power $p\ne-1$ integrate the
power and differentiate either log. This lowers log degree by one,
so a descending sweep terminates (`ibp`, `replacement`).
Writing the new denominator as $b+aA$ in the primitive base $A$,
one step uses $aA=(b+aA)-b$ for positive powers, or
$b=(b+aA)-aA$ for negative ones. Iteration gives `divide`
from `linearFactor`. Retain the constant of the boundary product at
both cutoffs before moving on. At zero, a factor $\log L$ has
zero constant and $\operatorname{Li}_1(\pm L)$ has coefficient
$(\pm1)^i/i$ for $i>0$. At one put $w=1-L$.
The factor $-\log w$ has no constant, while
$\log L=-\sum_{i>0}w^i/i$ and
$-\log(1+L)=-\log 2+\sum_{i>0} w^i/(i2^i)$.
Only the coefficient cancelling the primitive power is needed.
This proves `boundary`.

⟨1⟩2. **Simple poles.** A constant numerator gives zero except for
$1/(1+L)$, which gives $\log 2$. With numerator $\log L$, the
bases $L,1-L,1+L$ give $0,-\zeta(2),-\zeta(2)/2$ by the geometric
series. For $\log L\,\operatorname{Li}_1(\pm L)/L$ the two values
are $-\zeta(3),3\zeta(3)/4$. Reject any remaining numerator with only
$\operatorname{Li}_1$ and any uncancelled $\log 2$.

⟨1⟩3. **Two logs and a shifted pole.** With
$J_\pm=\int_0^1\log^2(1\mp L)\,dL/L$, the equal signs of the
polylogarithm and pole give $-J_+/2,J_-/2$ by parts.
The mixed terms must come with opposite coefficients. The integral
with positive pole minus the one with negative pole is then
$-\int_0^1\log(1-L)\log(1+L)\,dL/L$, by differentiating the product.
The three answers are $-\zeta(3),\zeta(3)/8,5\zeta(3)/8$.

* ⟨2⟩1. $J_+=2\zeta(3)$ follows by $L\mapsto1-L$. For $J_-$ put
  $u=1/(1+L)$ and integrate $\log^2 u(1/u+1/(1-u))$ from $1/2$
  to 1. With $T=\log 2$, the result is
  $T^3/3+2\zeta(3)-T^3-2T\operatorname{Li}_2(1/2)
  -2\operatorname{Li}_3(1/2)$ by two integrations by parts.
* ⟨2⟩2. To evaluate the halves use
  $\operatorname{Li}_2(u)+\operatorname{Li}_2(1-u)=
    \zeta(2)-\log u\log(1-u)$ and
  $\operatorname{Li}_2(-u/(1-u))=-\operatorname{Li}_2(u)
     -\log^2(1-u)/2$. Both follow by differentiating on $0<u<1/2$
  and taking the limit at zero. The same test with these two identities
  gives
  $$
  \operatorname{Li}_3(u)+\operatorname{Li}_3(1-u)
     +\operatorname{Li}_3(-u/(1-u))
   =\zeta(3)+\zeta(2)\log(1-u)
    -\tfrac12\log u\log^2(1-u)+\tfrac16\log^3(1-u).
  $$
  Set $u=1/2$ by continuity to obtain $J_-=\zeta(3)/4$.
  Expand $\log^2(1-L^2)$ and substitute $L^2$ to get the mixed
  integral (`logs`). This proves the final linear combination
  (`periods`) and the claim. QED.

**Checks and proof boundary.** [Bulk.lean](Bulk.lean) checks the
coordinate and coefficient algebra, synthetic division by induction,
and the conditional integration and endpoint identities. The analytic
integrals, uniform estimates, finite partial fraction inventories and
their Python generation are outside Lean. [bulk_checks.py](bulk_checks.py)
checks the photon factors against direct beta products, the linear
decompositions against exact point evaluation and final values against
the saved crossed rows, in all three channels of the arc constant and
after conversion. It includes a missing endpoint and unsupported
periods. The driver requires cancellation of the arc $\zeta(2)$
coefficient with [the local shift](arcs.md). This test alone leaves
both the rational and $\zeta(3)$ terms unconstrained. Failed checks,
resource exhaustion or rejection by the packed exponent limit in
[moments.py](../series/moments.py) supply no answer.
