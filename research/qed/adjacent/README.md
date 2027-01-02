# One adjacent pairing at three loops

[bare.txt](bare.txt) gives the raw coefficient of $b^{2n}$ for a single
AABB pairing, normalized by $\Gamma(1+\epsilon)^3$, in the
[series conventions](../series/README.md). Each line gives $n$, the
double pole, the simple pole, the finite rational part and the multiplier
of $\zeta(3)$ in that order. This is a bare graph, with no on-shell
matching or crossing included.

Run `bash research/qed/adjacent/check.sh` to check against saved momentum
and position-space results. Add `--full` to regenerate the complete file
through 100 photons. From this directory use `python3 -B adjacent.py 6`
to generate through twelve photons. [adjacent.py](adjacent.py) needs
only Python 3.10+ and the existing [lower-loop
coefficients](../twoloop/diagonal.py). The callable `batch(N,lower)`
takes that lower-loop table explicitly, or generates it if omitted.
The proof checks use Lean 4.37.1 through elan. The full script also
checks all 49 rows with a separate [modular calculation](replay.py) and
integrates the 14-photon row again [in position space](direct.py).

## Result and assumptions

**Claim.** Set $h=2b$, so $z=h^2$ in mass units. In the formal weak-field
series for the local single-circuit spinor graph, the raw AABB coefficient
for every $n\ge2$ through finite order is
$$
 A_n=4^n\left(\frac{R_0}{\epsilon^2}+\frac{R_1}{\epsilon}
     +R_2+E_n+J_n+32\zeta(3)\right)+O(\epsilon).
$$
All $R_i,E_n,J_n$ are rational. Steps 1–3 give the regulator terms $R$,
4–6 give the endpoint $E_n$ and the single radial integral, and 7–8 give
its rational part $J_n$ and the all-order period. In particular the
$\zeta(3)$ channel in the raw **$b$** series after the two local terms are
removed is $32(4b^2)^2/(1-4b^2)$. No fit or input three-loop master
values enter the construction.

For four photons the lower-loop inputs in $z$ units are
$(1/240,1/240,0)$ and $(-1/80,-3/320,671/25920)$.
They give $R=(7/5,83/60,-3037/405)$. The unpaired level and endpoints
give $E_2=317/360$, and $J_2=-147/4$. Thus the raw finite rational
part is $16(-3037/405+317/360-147/4)=-281026/405$, with
$16\cdot32=512$ multiplying $\zeta(3)$.

Use Euclidean Feynman gauge, four physical axes and $d-4=-2\epsilon$
spectators, $\operatorname{tr}1=4$. Assume the proper-time Dirac
resolvent and massless photon kernel of [series §1](../series/README.md),
the magnetic Weyl product of [background §3](../background/README.md),
cyclic dimensional regularisation with vanishing integrated total
derivatives and scaleless integrals, and the [lower-loop
calculation](../twoloop/README.md). In particular we use meromorphic
continuation of the coefficient integrals, and continuity at $d=4$ of
absolutely convergent subtractions with an integrable power margin. Power
estimates below are four-dimensional estimates with such margins. As usual
they apply to the dimensionally continued radial integrals around four
dimensions, allowing arbitrarily small losses of powers or logarithms.
The analytic inputs also include Gaussian heat traces, the two harmonic
oscillators of a constant field, Euler–Maclaurin, and the beta and gamma
integrals and their expansions. All uses of the weak-field expansion are
at **fixed order**, with a UV cutoff when needed.

### ⟨1⟩1. Separate the local one-loop pole

Let $X=\gamma\cdot\nabla$, $S=(1+X)^{-1}$. In Weyl symbols the one-loop
self-energy without coupling is
$$
 \Sigma(p)=\int\frac{d^d\ell}{\pi^{d/2}\Gamma(1+\epsilon)}
        \frac{\sum_\mu\gamma_\mu S(\ell)\gamma_\mu}{(p-\ell)^2}.
$$
Write $\operatorname{Tr}$ for the spin and volume-normalised central
trace with the same momentum measure. Products are operator products.
The two independent photons each shift one propagator, so the adjacent
integral is $\operatorname{Tr}[(\Sigma S)^2]$ by the AABB routing.

* ⟨2⟩1. At zero field set $t=p^2$, $X(p)=i\gamma\cdot p$. Combining
  the two denominators gives
  $$
  \frac1\epsilon\int_0^1
   [d+(d-2)\lambda X(p)] [(1-\lambda)(1+\lambda t)]^{-\epsilon}\,d\lambda .
  $$
  Here $\ell$ is shifted by $\lambda p$ and the odd part integrates
  to zero. The pole is $(4+X)/\epsilon$. At any fixed momentum, each
  positive field degree lowers the internal propagator order by two
  (the Weyl expansion or the Gaussian in [background §4](../background/README.md)).
  Thus the other terms are UV finite. The same pole in operator form
  gives $(4+X)S/\epsilon=(1+3S)/\epsilon=:C$.
* ⟨2⟩2. Write $M=\Sigma-(4+X)/\epsilon$, $B=\Sigma S$. Then
  $$
   \operatorname{Tr} B^2=\operatorname{Tr}[(MS)^2]+
         2\operatorname{Tr}BC-\operatorname{Tr}C^2 .
  $$
  This uses cyclicity and `subtract` in [Adjacent.lean](Adjacent.lean).
  The square on the right still has a large-central-momentum divergence.

### ⟨1⟩2. Evaluate the terms with local factors

At $[h^{2n}]$ write $C_1,C_2$ for the one-loop and bare two-loop
coefficients of [diagonal.py](../twoloop/diagonal.py), and
$p=4-4n$, $p_j=p-2j\epsilon$. Here and below a coefficient is understood
on traces containing the field.

* ⟨2⟩1. Before setting $m=1$, the determinant trace is $-2C_1$ and
  $\operatorname{Tr}B=-16 C_2$ at unit mass. The fixed-$eF$
  homogeneities are $p_1,p_2$ including the regulator. Since
  $\partial_m S=-S^2$, differentiating gives
  $$
  T:=\operatorname{Tr}S=-2p_1 C_1,\qquad
  \operatorname{Tr}S^2=-(p_1-1)T,\qquad
  \operatorname{Tr}BS=8p_2 C_2 .
  $$
  In the last identity both electron lines contribute equally by exchange
  of the endpoints in the two-loop trace.
* ⟨2⟩2. Insert these in ⟨1⟩1. The identity has no positive-degree
  coefficient. Thus the local terms give
  $$
   (48p_2-32)C_2/\epsilon+(30-18p_1)p_1 C_1/\epsilon^2 .
  $$
  See `lower`. These are graph identities, independent of any physical
  mass counterterm.

### ⟨1⟩3. Isolate the last UV divergence

**Claim.** For $k=2n\ge4$ the tail to remove from the central spin trace
of $(MS)^2$, after angular averaging but **before** its radial measure,
is
$$
 \frac{2T}{t^2}\frac{A\,\mathrm B(1-\epsilon,1-\epsilon)t^{-\epsilon}+C_*}
                      {\epsilon}\,\mathbf1_{t\ge1},
 \qquad
 A=-2d-\frac{(d-2)^2}{d},\quad C_*=2d+\frac{2(d-2)}d .
$$

⟨2⟩1. **Power counting.** Write $P=|p|$, and subscripts for field
degree. The electron symbol $S_j$ has order $-1-2j$ and its derivatives
lower the order as usual. The subtracted $M_0$ has order 1 up to logs.
The convolution in ⟨1⟩1 gives orders $-1$ for $M_1$ and at most $-2$
for $M_{j\ge2}$. Indeed split at $|\ell|=P/2$. In the outer region scale
by $P$, using local integrability at $\ell=p$. In the inner region the
kernel is $O(P^{-2})$ and the zeroth moment of $S_j$ is absolutely
integrable for $j\ge2$. For derivatives use a smooth split and move
derivatives of the massless kernel near $p$ onto the massive symbol.
Each derivative gains a power. A field degree from a Weyl product adds
two derivatives. If no $M_j$ has $j\ge2$, the product has order at most
$-2k$. If two do, it has order at most $-6$. If one does and another
degree occurs elsewhere, its order is at most $-5$.
Thus only $2\operatorname{tr}(M_k S_0 M_0 S_0)$ can contribute,
using cyclicity for the two choices.

⟨2⟩2. **Soft line.** For $k\ge4$ use
$1/t+2p\cdot\ell/t^2$ in the convolution for $M_k$. The second absolute
moment is finite and the discarded term in $M_k$ is $O(P^{-4})$ by the
same split. Write $M_0=a+v X(p)$. From ⟨1⟩1 ⟨2⟩1, at leading order
$$
 f=\mathrm B(1-\epsilon,1-\epsilon)t^{-\epsilon},\qquad
 a=(df-4)/\epsilon,\quad v=((d-2)f/2-1)/\epsilon .
$$
Here replacing $1+\lambda t$ by $\lambda t$ costs one inverse $t$
up to logs or small powers, as seen by splitting at $\lambda=1/t$.
The scalar and slash coefficients of $S_0 M_0 S_0$ are respectively
$(-a+2v)/t$ and $-v/t$ at leading order by `hard_product`.
The scalar part of the angular average uses $\sum_\mu\gamma_\mu^2=d$.
For the slash part use
$\langle(p\cdot\ell)X(p)\rangle=t X(\ell)/d$,
$\sum_\mu\gamma_\mu X(\ell)\gamma_\mu=(2-d)X(\ell)$ and
$\int\operatorname{tr} X(\ell) S_k(\ell)=-T$. The latter follows from
$(1+X)S=1$ after the integrated Weyl derivative vanishes. The combination
is therefore $d(-a+2v)-2(d-2)v/d$. Substitution gives the stated tail
by `hard_contraction`. This proves the claim. QED.

⟨2⟩3. **Restore its dimensionally regulated integral.** The measure is
$t^{1-\epsilon}\,dt/(\Gamma(2-\epsilon)\Gamma(1+\epsilon))$. Hence
the tail contributes
$$
 \frac{2T}{\epsilon^2}
 \frac{A\,\mathrm B(1-\epsilon,1-\epsilon)/2+C_*}
      {\Gamma(2-\epsilon)\Gamma(1+\epsilon)}
 =\frac{2T}{\epsilon^2}
    (9/2-25\epsilon/4-153\epsilon^2/8+O(\epsilon^3)).
$$
The beta coefficients are $(1,2,4-\zeta(2))$ and the inverse gamma
product gives $(1,1,1-\zeta(2))$. The $\zeta(2)$ terms cancel.
The integrand of the subtracted tail at $\epsilon=0$ including the
measure is $2T(0)(-17+9\log t)\,dt/t$ for $t\ge1$.
See `angular_jets`, `tail_jets` and `tail_limit`.

⟨2⟩4. **Regulator formula.** Combining ⟨1⟩2 with ⟨2⟩3 gives the
three coefficients $R_0,R_1,R_2$ in increasing order of $\epsilon$
through degree two in
$$
  (12-18p+61\epsilon+153\epsilon^2/2)(p-2\epsilon) C_1
     +(48p-32-192\epsilon)\,\epsilon C_2 .
$$
This is `regulator` in Python and `restore` in Lean. In particular, the
slope of the bare two-loop graph is needed. The remaining integral is
UV convergent by ⟨2⟩1–2 and can now be computed at $d=4$.


### ⟨1⟩4. Turn a photon insertion into an integral of heat kernels

Use $F=i(\gamma_1\gamma_2+\gamma_3\gamma_4)$, $T_J=iJ$ and
$D=-X^2=\Pi^2-bF$, with $\Pi=-i\nabla$. Thus $D$ commutes with $X$.
Write $s_b=\sinh(bs)/b$, $H_s=b\coth(bs)$ and $K_s=\exp(-s\Pi^2)$
for the scalar heat operator. Write $E_s=\exp(bsF)$. We denote its
spin sectors by $q=\pm1$ for $F=2q$ and by $0$ for $F=0$.

⟨2⟩1. **Exchange the relative width for a time.** At separation $r$ the
normalised photon is $4/r^2$. Multiplying the kernel of $K_s$ by it gives
$$
 \frac4{r^2} K_s(r) = \int_0^s \frac{dt}{s_b^2}\,K_t(r).
$$
Indeed $K_s(r)$ has its common parallel transporter times
$\exp(-H_s r^2/4)/(4\pi s_b)^2$ and $H'_t=-1/t_b^2$.
The identity is used away from coincidence. The UV extension at the
origin is fixed below, using the zero-field dimensional computation.

⟨2⟩2. **Scalar numerator.** With $e^{-s}$ omitted, the spinor kernel
is $(1-X)K_s E_s$. Summing the physical photon sandwich
$\sum_\mu\gamma_\mu E_s\gamma_\mu$ gives 4 on the $q$ sectors and
$4\cosh(2bs)$ on the zero sector. In fact each gamma flips one of the
two signs of $i\gamma_1\gamma_2,i\gamma_3\gamma_4$. In the integrand
of ⟨2⟩1 replace $K_t$ by $e^{-tD}E_{-t}$. The scalar multipliers
of $e^{-tD}$ are now $4e^{-qht}$ and $4\cosh(hs)$, respectively.

⟨2⟩3. **Vector numerator.** Write $V_s=\gamma\cdot(e^{bsT_J}r)/(2s_b)$.
Differentiating $K_s$ gives $-XK_s=V_s K_s$ including differentiation of
the phase. The odd Clifford element $V_s E_s$ consists of grades 1 and
3. The four-dimensional photon sandwich multiplies these by $-2,+2$,
so is $-2$ times reversal. Reversal takes $V_s E_s$ to $E_{-s}V_s$.
The commutator $[F,\gamma\cdot v]=2\gamma\cdot T_J v$ implies
$V_s=E_{s/2}(\gamma\cdot r)E_{-s/2}/(2s_b)$. Consequently after
⟨2⟩1 the odd numerator times $K_t$ becomes
$$
 -2 E_{-s}V_s K_t
  = 2\,\frac{t_b}{s_b}\,E_{-(s+t)/2} X E_{-(s+t)/2}e^{-tD}.
$$
Each $X$ joins the zero sector to one of the $q$ sectors. In either
direction this gives $2(t_b/s_b)e^{-qb(s+t)} X$ times $e^{-tD}$ on
that transition.

⟨2⟩4. **Choose the blocks.** The scalar oscillator levels are
$\Pi^2=h(N+1)$ for $N\ge0$, with multiplicity $N+1$ and common
density $h^2$. Equivalently, two independent oscillators have
$N=N_1+N_2$ and $h^2\sum_{N\ge0}(N+1)e^{-sh(N+1)}=s_b^{-2}$.
For $x=jh>0$ the $D$ level in sector $q$ has multiplicity $j+q$.
There are $2j$ zero-sector states. Since $X^\dagger=-X$ and
$X^2=-x$, the images by $X/\sqrt x$ of the two $q$ sectors are
orthogonal and exhaust this zero sector (`level_count`).
At $j=0$ there is one unpaired $q=+1$ state annihilated by $X$.
Thus it suffices to work on a pair with $X^2=-x$ and replace $h$
by $qh$ in its coefficients.

### ⟨1⟩5. Compute the three scalar functions of one pair

Take $q=+1$, write $L=\log(1+x)$, $t=\lambda s$, $z'=hs$, and set
$$
 P(u)=\frac{u^2 e^u}{(e^u-1)^2},\qquad Q(u)=\frac{u^3 e^u}{(e^u-1)^3}.
$$
On the pair, $M=\operatorname{diag}(a,d_0)+vX$ in sector order
$(+1,0)$. Here $d_0$ is a scalar function, independent of the dimension
symbol. The three scalar kernels after extracting $e^{-s(1+\lambda x)}
\,ds\,d\lambda/s$ from ⟨1⟩4 are
$$
 f_a=4P(z')e^{-\lambda z'},\qquad f_d=4P(z')\cosh z',\qquad
 f_v=2Q(z')\frac{1-e^{-\lambda z'}}{z'} .
$$

⟨2⟩1. **Fix the contact term.** The finite value of each function $g$
is its constant $c_g$ plus the integral
$$
 \int_0^\infty \frac{e^{-s}ds}{s}\int_0^1
 \left[e^{-\lambda sx}f_g(z',\lambda)-f_g(0,\lambda)\right]d\lambda,
 \qquad(c_a,c_d,c_v)=(2,2,1/2).
$$
To see this, cut the massive time at $s=\eta$ before ⟨1⟩4. As $\eta$
decreases only the $s=0$ term multiplying $1$ or $X$ is divergent.
In Weyl symbols all explicit positive field orders of the self-energy
are convergent by ⟨1⟩1, and removing this same local term alters only the
field-independent symbol. Thus the finite local constants are fixed by
⟨1⟩1 ⟨2⟩1 at $t=0$ after pole subtraction. They are $2$ and $1/2$,
including the $d$ dependence of the photon sandwich. This also fixes
any finite part proportional to $X$. Integrating the difference of the
zero-field exponentials gives $-\log(1+\lambda x)$, hence at order zero
$$
 a=d_0=6-4(1+x)L/x,\qquad v=1-1/x+(1/x^2-1)L .
$$
All apparent singularities at $x=0$ here and below are removable in
the combined functions.

⟨2⟩2. **Positive field orders.** For degree $m\ge1$ integrate $s$
first. Each $\lambda^i$ in $[u^m]f_g(u,\lambda)$ contributes
$(m-1)!\, I_{m,i}$, with
$$
 I_{m,i}=\int_0^1\frac{\lambda^i\,d\lambda}{(1+\lambda x)^m}.
$$
Writing $B_i$ for the Bernoulli numbers ($B_1=-1/2$), the coefficients
of $P$ are $p_i=(1-i)B_i/i!$ by differentiating $u/(e^u-1)$.
Also $2Q=(2-u)P-uP'$ and $P\cosh u=P+u^2/2$
(`heat_derivative` and `scalar_heat`). Finally
$\int_0^1 P(u)e^{-\lambda u}d\lambda=u/(e^u-1)$ gives
$[h^m]a(0,h)=4B_m/m$. This yields `blocks` and the unpaired state in
`traces`.

⟨2⟩3. **A triangular table.** Put $w=x/(1+x)$, $r=1/x=w^{-1}-1$,
$u=1/(1+x)=1-w$. Direct integration gives
$I_{1,0}=rL$, $I_{1,i+1}=r(1/(i+1)-I_{1,i})$.
Integrating the derivative of $\lambda^i/(1+\lambda x)^m$ gives
$$
 I_{m+1,0}=r(1-u^m)/m,\qquad
 I_{m+1,i+1}=r((i+1)I_{m,i}-u^m)/m .
$$
Only $0\le i\le m+1$ on row $m$ are required. The operations produce
Laurent polynomials in $w$ of width $O(m)$, linear in $L$.
`lambda_exact` in [Radial.lean](Radial.lean) proves uniqueness and
the recursive solution, using row number $m-1$.

### ⟨1⟩6. Trace and collect endpoints

⟨2⟩1. Let $F(x,h)$ denote the trace of $(MS)^2$ on the pair, with the
spin matrix of ⟨1⟩4 now implicit. Since $S=(1-X)/(1+x)$, squaring the
trace of $MS$ and subtracting twice its determinant gives
$$
 F=\left((1-w)(a+d_0)+2wv\right)^2
    -2(1-w)a d_0-2w v^2,\qquad G(x,h)=(x+h)F(x,h).
$$
See `paired_trace` and `compact_trace`. The trace over levels is
$$
 h^2 a(0,h)^2 + h\sum_{j\ge1}\left(G(jh,h)+G(jh,-h)\right).
$$
A common smooth UV cutoff on the level $x$ is understood before
subtracting ⟨1⟩3.

⟨2⟩2. **Consistency of the cutoff.** One can insert
$e^{-D/\Lambda}$ into the four-dimensional operator trace and
$e^{-t/\Lambda}$ into the tail integral. At zero field they are the
same weight. In the integrated Weyl trace the star between the product
and the last factor disappears by integration by parts. The order $i$
symbol of the heat cutoff is $\Lambda^{-i}$ times a Gaussian in
$p/\sqrt\Lambda$ times a polynomial there, by the heat formula.
For $i>0$ these extra terms vanish as $\Lambda\to\infty$ at $k\ge4$.
Indeed for $i\ge3$ even the degree-zero trace grows only as
$O(\Lambda^2)$ up to logs. For $i=2$ the other factor has degree
at least two and symbol order at most $-3$. For $i=1$ the other
factor has degree at least three, also of order at most $-3$, by
⟨1⟩3. In the latter cases the integral grows at most as
$\Lambda^{1/2}$ up to logs. Thus no extra finite terms come from the
cutoff. Once the common tail is subtracted the integral is convergent,
so a sharp upper cutoff on **the radial integral** gives the same
limit. There is no sharp cutoff on the oscillator sum.

⟨2⟩3. **Euler–Maclaurin.** At fixed $\Lambda$, expand the smooth
summands in $h$ and apply the endpoint formula with spacing $h$.
At every finite order, derivatives of the kernels in ⟨1⟩5 on a small
real field interval have at most polynomial growth in $x$ after
integration in $s,\lambda$, by the mass exponential. The heat cutoff
ensures integrability of the derivatives needed for the remainder.
Take more derivatives than the order requested. In each endpoint
coefficient remove the cutoff by the limit $\Lambda\to\infty$.
The $-h/2$ term is odd and drops out. With $G_m=[h^m]G$, the
rational endpoint contribution is
$$
 E_n=[h^{2n-2}]a(0,h)^2-
       \sum_{j=1}^n \frac{B_{2j}}j [x^{2j-1}]G_{2n-2j}(x).
$$
The two equal signs give $2(2j-1)!/(2j)!=1/j$
(`paired_boundary`). For `boundary`, expand $L=-\log(1-w)$ using
$[w^i]L=1/i$ and $[w^i]L^2=2H_{i-1}/i$ for $i>0$, with
$H_j=\sum_{l=1}^j 1/l$. The second identity follows by replacing
$1/(l(i-l))$ by $(1/l+1/(i-l))/i$. All negative powers must cancel.
For $p\ge i>0$, $[x^p]w^i=(-1)^{p-i}\binom{p-1}{i-1}$. These finite
sums require no sampling of the level.


### ⟨1⟩7. Perform the radial integral over the continuum

⟨2⟩1. **Check the UV coefficient independently.** At $k=2n\ge4$ the
leading terms of $a_k,(d_0)_k,v_k$ are respectively
$T(0)/x,T(0)/x,-T(0)/(4x^2)$. In fact $T(0)=4p_k(k-2)!$
from the one-loop formula. In ⟨1⟩5, $I_{k,0}\sim1/((k-1)x)$ and
$I_{k,1}\sim1/((k-1)(k-2)x^2)$ by scaling $\lambda$. The first
coefficient in $f_v$ uses $[u^k]Q=(2-k)p_k/2$ since $p_{k-1}=0$.
All other terms are lower by a power up to logarithms. More generally
the scalar coefficients at positive order are $O(1/x)$ up to logs,
$v_1=O(1/x)$ and $v_{m\ge2}=O(1/x^2)$ up to logs. These bounds follow
from the same rescaling, with the upper limit $x$ retained. In $F_k$
all products with two positive degrees are therefore $O(x^{-3})$
up to logs. Also $F_{k-1}=O(x^{-2})$ up to logs. The leading part of
$xF_k+F_{k-1}$ is
$$
 \frac{T(0)}{x}\left(7(1-L)-4(6-4L)\right)
   =\frac{T(0)}{x}(-17+9L),
$$
using the degree-zero functions of ⟨1⟩5. This agrees with the subtraction
from ⟨1⟩3 including both signs of $h$.

⟨2⟩2. **Remove the logarithmic endpoint.** Put
$H(w,L)=G_k/(1-w)$ and evaluate $H(1,L)$ formally holding $L$ fixed.
The preceding step forces $H(1,L)=T(0)(-17+9L)$ since a polynomial
in $L$ cannot decay at infinity unless identically zero. Thus both
divisions in
$$
 W(w,L)=\frac{H(w,L)-H(1,L)}{1-w},\qquad
 J_n+32\zeta(3)=2\int_0^1 W(w,-\log(1-w))\,dw
$$
are exact Laurent divisions. The integral equality with its period
still to be proved follows from $dx=dw/(1-w)^2$. Subtracting
$H(1,L)\,dw/(1-w)$ through $x=R$ integrates the polynomial
$T(0)(-17+9L)$ between $L=0$ and $\log(1+R)$. The tail of ⟨1⟩3
integrates the same polynomial through $\log R$, so their difference
vanishes in the limit. The prefix sums in `divide` give the unique
quotient recursively with zero initial coefficient before the first
degree. A nonzero remainder prevents exact division (`divide_exact`).

⟨2⟩3. **Moments.** Write $H_q^{(2)}=\sum_{l=1}^q l^{-2}$.
For $j=0,1,2$ integrate each $w^m L^j$ by taking the finite part at
$s=0$ of $j![\lambda^j]\mathrm B(m+1+s,1-\lambda)$. This regulator
is linear and disappears on the full expression regular at $w=0$.
The three answers, in increasing $j$, are
$$
\begin{array}{c|ccc}
m & 0\text{ logs} & 1\text{ log} & 2\text{ logs}\\\hline
q-1,\ q>0 & 1/q & H_q/q & (H_q^2+H_q^{(2)})/q\\
-1 & 0 & \zeta(2) & 2\zeta(3)\\
-1-q,\ q>0 & -1/q & (H_q-2H_{q-1})/q &
 (2H_{q-1}H_q-3(H_{q-1}^2-H_{q-1}^{(2)})+2\zeta(2))/q
\end{array}
$$
For $m\ge0$ start with $\mathrm B(1,1-\lambda)=1/(1-\lambda)$
and use the forward beta shift. For $m=-1$ expand
$\mathrm B(s,1-\lambda)=1/s+\zeta(2)\lambda+\zeta(3)\lambda^2+
O(\lambda^3)+O(s)$. For negative shifts multiply by
$(q+\lambda-s)/(q+1-s)$ from $s-q$ to $s-q-1$. The pole coefficient
at $s-q$, $q>0$, is
$\lambda/q+H_{q-1}\lambda^2/q+O(\lambda^3)$. Keeping this pole gives
the stated constants by induction, including the $2\zeta(2)/q$.
See `positive_step`, `negative_seed`, `negative_step` and `beta_unique`.
The rational parts times the polynomial coefficients, doubled, define
$J_n$.

### ⟨1⟩8. Prove the period for every order

⟨2⟩1. **Two residues.** For a Laurent polynomial $W$ quadratic in $L$,
⟨1⟩7 gives, before the outer factor 2,
$$
 [\zeta(3)]\int W\,dw = 2\operatorname{Res}_{w=0}([L^2]W\,dw),
 \qquad
 [\zeta(2)]\int W\,dw =
 \operatorname{Res}_{w=0}\left((\partial_L W)(w,-\log(1-w))\,dw\right).
$$
For example $w^{-q-1}L^2$ with $q>0$ contributes $2/q$ to the second
residue. `periods` in [Radial.lean](Radial.lean) proves both rules on
arbitrary lists of negative-degree terms. The subtracted $H(1,L)/(1-w)$
has neither residue. We can return to $G_k\,dx$ by invariance of
residue under $w=x/(1+x)$.

⟨2⟩2. **Sum the logarithms.** Treat $L$ as an independent variable
and put $U=1+1/(x+h)$. The three coefficients of $L$, summed as formal
field series, are
$$
 a_L=-4U,\qquad d_L=-4(1+x)/x,\qquad v_L=(1-x)U/x .
$$
Indeed, the log coefficient of $I_{m,i}$ is zero for $i<m-1$.
For $i=m-1,m,m+1$ it is respectively
$x^{-m},-m x^{-m-1},m(m+1)x^{-m-2}/2$ by the recurrence of ⟨1⟩5.
Since $p_1=0$ and $Q$ starts with $1-u/2+0u^2$, at positive degree
$m$ one obtains $-4(-1)^m x^{-m-1}$ for $a_L$,
zero for $d_L$ and $(-1)^m(x^{-m-2}-x^{-m-1})$ for $v_L$.
With ⟨1⟩5's degree zero these are the displayed geometric sums.
See `logI_below`, `logI_top`, `logarithms`, `geom_exact` and
`geom_equation` in [Periods.lean](Periods.lean).

⟨2⟩3. **Quadratic coefficient.** Substitution into the trace of ⟨1⟩6
gives
$$
 [L^2]F = B U^2-16 U/x+16/x^2,\qquad
 B=2-2/x+8/(1+x).
$$
The Landau weight is crucial. Since
$(x+h)U^2=x+h+2+1/(x+h)$ and $(x+h)U=x+h+1$, every contribution to
$[L^2]G$ except $B/(x+h)$ has degree at most one in $h$.
At degree $k=2n$ this leaves $(-1)^k x^{-k-1} B$. The residue is
$(-1)^k 8(-1)^k=8$. Both signs of $h$ and the factor 2 from the moment
give $32$ at every order, or $32\cdot4^n$ in the raw $b$ convention.
See `quadratic_log`, `weighted_log`, `sign_cancel` and `zeta_three`.

⟨2⟩4. **No second period.** For the derivative in ⟨2⟩1 use the chain
rule. After substituting the Taylor expansion of $L$, all undifferentiated
$a,d_0,v$ are regular at $x=0$ coefficientwise. The three derivatives
from ⟨2⟩2 multiplied by $x+h$ are regular or have at worst a simple
pole. At $x=0$ the trace reduces to $a^2+d_0^2$, so its $v$ derivative
vanishes. Only $d_L$ contributes and the residue is $-8h\,d_0(0,h)$.
This is odd by $P\cosh$, hence absent at every even order (`zeta_two`).
This proves the claim of ⟨1⟩7 and the result by ⟨1⟩3–6. QED.

## Scope of verification and cost

* The four standalone Lean 4 Std modules check the named algebra,
  recurrences and residue steps using the repository's pinned toolchain.
  They take the analytic identities as inputs. The operator construction,
  UV estimates, passage to Euler–Maclaurin and correspondence of the
  Python implementation to the mathematics are paper arguments.
  There is no claim of a kernel replay of each large rational number.
* [checks.py](checks.py) compares all four slots against the saved
  [momentum reductions](../masters/) at $n=2,3$ and the direct
  [position-space inputs](../series/predictions.py) at $n=2,\ldots,5$.
  At $n=6$ it uses the four slots reported from a separate direct series
  integration, transcribed as `SIX`. [direct.py](direct.py) runs that
  integration for any order up to 11. See [below](#a-second-integration).
  For example $n=2$ is
  $(112/5,332/15,-281026/405,512)$. Independent tests expand the
  $\lambda$ integral directly at $x=0$ and shift the beta jets in
  both directions. Mutations test a wrong UV subtraction, a wrong
  period, a bad endpoint and a wrong two-loop slope. Changing the
  last input by one at $n=2$ leaves both poles unchanged and shifts
  the raw finite part by $-3584$.
* For $K=2N$ the table in ⟨1⟩5 constructs $\sum_{m=1}^K(m+2)$
  moments and keeps only one previous row while building the next.
  The three scalar functions have $O(K^2)$ rational entries. Forming
  all trace squares costs $O(K^4)$ coefficient products by pairing
  two field degrees and two Laurent exponents. The other operations
  in this reduction need at most $O(K^3)$ arithmetic steps. These
  estimates exclude integer bit costs and generating the lower-loop
  input. At $K=100$ there are 5,250 lambda moments and 101 paired
  trace coefficients. Counting one `len(left)*len(right)` per call
  to `product` gives 48,672,693 integer products in 10,353 calls.
  No six-variable Schwinger expansion or enumeration of external
  labels enters the adjacent calculation.
* At code revision `32d4856` on a shared Core i7-1365U, Linux x86-64,
  CPython 3.12.3, a single `/usr/bin/time -v python3 -B adjacent.py 50`
  from this directory took 66.37 user and 0.04 system seconds,
  66.72 s elapsed and 28,016 KiB maximum RSS. This generated the
  15,262-byte [table](bare.txt) including the lower-loop computation,
  one CPU thread, without Lean. The full script also checks Lean
  with two threads, runs the small tests and diffs a fresh generation
  against all 49 rows, then runs the modular check below. These are
  exploratory measurements.
* Every recurrence is bounded by the requested order, with nonzero
  numerical pivots and exact rational arithmetic. The CLI assembles
  the entire batch before printing. Missing lower inputs, failed
  divisions, uncancelled endpoint poles, a tail or period mismatch
  and resource exhaustion do not certify an answer. Higher rows
  beyond the independent comparisons are predictions of this route.

## A second integration

`python3 -B direct.py 7` evaluates the same AABB pairing with the
[position-space reduction](../series/README.md) and requires equality in
all four slots of [bare.txt](bare.txt). It uses the heat kernel trace and the
reduction to three masters. The self-energy, the pair formula and the
lower-loop table of this page do not enter.

On 2 January 2027 all four slots agreed at $n=7$ to $11$, so the finite part
now has two integrations **through 22 photons**. That run called the same
functions just before the script was committed. The orders ran side by side and
took 105, 290, 693, 1417 and 2818 seconds. The integer packing of the
reduction stops at $n=11$. `--full` repeats $n=7$ with the script.

## A second calculation of the rational part

Run `python3 -B replay.py` here or use the full script.
[replay.py](replay.py) tests all three rational slots at all 49 orders
modulo 65,537. It takes the same lower-loop input and the analytic
pair formula. It imports no code from the adjacent producer. This
checks the implementation of the higher rows beyond the stored
diagram and position-space controls. Modular agreement cannot prove
rational equality. A change by a multiple of the modulus can go
undetected. The test changes the hundred-photon finite part by one
and requires rejection. The $\zeta(3)$ column is checked directly
against ⟨1⟩8.

**Claim.** Given the pair formula, the following calculations recover
the three slots modulo the indicated modulus. Arithmetic takes place
after reduction of rational coefficients. All inversions must succeed.

⟨1⟩1. Compute $P,Q$ from ⟨1⟩5 by dividing $e^u$ twice or three times
by $(e^u-1)/u$. Integrate $\partial_\lambda(\lambda^i/(1+\lambda x)^{k-1})$
at **fixed** $k$ to get
$$
 (i+1-k)x I_{k,i}=(1-w)^{k-1}-[i=0]-i I_{k,i-1} .
$$
At the singular pivot $i=k-1$ substitute
$y=\lambda x/(1+\lambda x)$. The integral of $y^{k-1}/(1-y)$ from
zero to $w$ gives
$x^{-k}(L-\sum_{j=1}^{k-1}w^j/j)$ for $I_{k,k-1}$.
Thus a fresh seed and a within-row recurrence suffice (`fixed_denominator`
in [Replay.lean](Replay.lean)).

⟨1⟩2. Directly multiply the matrices $MS$ from ⟨1⟩6 at $L=0,1,-1$
and at $w=3^{256j+1}$ for $0\le j<256$. Here $L$ is an independent
formal variable. Solve the three-point quadratic system and project
onto $w^m$ by averaging against $w^{-m}$. Indeed, ⟨1⟩5's lambda table
on row $k$ has exponents from $-k-2$ to $k-1$ by induction. Including
degree zero and the quadratic trace of ⟨1⟩6 requires only
$-104\le m\le102$ through $k=100$. The script checks that the grid
avoids $1$ and the average vanishes for every nonzero exponent
difference of magnitude below 256. Linearity therefore recovers
every coefficient (`interpolate_log` and `grid_exact`).
The grid size and the range are fixed here for the stored table.

⟨1⟩3. For the endpoint, use $w^m L^j=x^m\partial_s^j(1+x)^{s-m}|_{s=0}$.
Thus the coefficient at $x^r$ is zero for $r<m$ and otherwise
$j![s^j]\binom{s-m}{r-m}$. Incrementing $r$ multiplies the binomial
by $(s-r)/(r+1-m)$, which gives the three-component update
(`endpoint_step`).

⟨1⟩4. For the continuum, take the rational constant at both cutoffs
of $\int w^m L^j\,dw/(1-w)^p$ and denote it by $J_p(m,j)$. Cut off
the upper endpoint at $w=1-\eta$. The removed divergent integrals in
⟨1⟩7 are polynomials in $-\log\eta$ without constant term, and all
lower singularities cancel by regularity. Thus linearity gives the
desired functional by using $J_3(m+1,j)$ on $F_k$ and $J_2(m,j)$ on
$F_{k-1}$, with the factor 2 for the two sectors.

* ⟨2⟩1. At $p=0$, $m=-1$ all rational parts vanish by ⟨1⟩7.
  For $n=m+1\ne0$, integrate by parts using $(w^n-1)/n$ as primitive
  of $w^m$. At the upper endpoint its product with $L^j$ tends to zero.
  At zero the contribution to $n J_0$ is
  $[j=0]-[w^{-n}]L^j$. The remaining integral adds $j$ times the
  signed sum of $J_0(i,j-1)$ over $\min(n,0)\le i<\max(n,0)$, with
  sign that of $n$, by expanding $(1-w^n)/(1-w)$. See `cutoff_ibp`.
* ⟨2⟩2. For $p=1,2,3$ start at $m=0$ with
  $j!/(1-p)^{j+1}$ for $p\ne1$, zero for $p=1$, obtained by using
  $L$ as variable and taking the upper constant. Shift in either
  direction by $J_p(m,j)-J_p(m+1,j)=J_{p-1}(m,j)$ (`cutoff_shift`).

⟨1⟩5. Add the unpaired state by integrating its polynomial directly
at $x=0$. Reassemble the local and hard terms separately from
⟨1⟩2 and ⟨1⟩3 and restore $4^n$. This gives the claimed check. QED.
