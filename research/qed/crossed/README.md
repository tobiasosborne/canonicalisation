# The crossed circuit at arbitrary multiplicity

[The massive banana calculation](banana.md) supplies the remaining
period. [The table](coefficients.csv) gives the full raw crossed
$\zeta(3)$ multiplier through 100 photons.

## A closed mixed-master contribution

For a single bare ABAB pairing, put $h_n=[x^{2n}]x\coth x$. At order
$b^{2n}$, with the full trace and $n\ge2$, write $tT+mM+vN$ in
[the momentum basis](../masters/README.md), or $P+QG+V\mathcal B$ in
[the position-space basis](../series/README.md) after dividing by
$\Gamma(1+\epsilon)^3$. Under the analytic hypotheses below,

$$
\boxed{m(4)=3[\epsilon^{-3}]Q
 =-24\cdot4^n-96(n+1)(2n-1)!\,h_n .}
$$

The rational coefficient $m(d)$ is regular at 4. In these units the mixed
part of the **finite** $\zeta(3)$ multiplier is $8m(4)/3$. If the adjacent
contribution is $32\cdot4^n$ per pairing, the geometric terms cancel
between the three pairings. Their remaining mixed contribution after
the $1/(128\cdot4^n)$ conversion is $-2(n+1)(2n-1)!h_n/4^n$.
This leaves the massive banana, rational terms and matching separate.

Run `bash research/qed/crossed/check.sh` using Python 3.10+ and the pinned
Lean 4 Std. Run `python3 -B research/qed/crossed/mixed_cut.py 2 3 4 5 50`
for the formula. Its only growing table contains $n+1$ Riccati coefficients,
computed by the [series recurrence](../series/Borel.lean). The raw values
of $m(4)$ start at $-1728/5,-34304/21,-5632,-319488/11$.

## 1. A logarithmic projector

**Hypotheses.** Adopt the [background conventions](../background/README.md)
and [IBP and analytic master inputs](../masters/README.md). Work at generic
$d=4-2\epsilon$ first. Assume the Baikov change of variables, vanishing of
integrated total derivatives on the cut as well as the original cycle,
and meromorphic continuation of the beta integrals below. Specifically use
the continued cut which first takes small-circle residues and then integrates
on the displayed real cell. Surface terms are understood by analytic
continuation, with auxiliary indices as needed. Only finitely many
coefficient operations occur at each order.

**Claim.** For a signed scalar row with powers $(a,b,c,h,u,v)$ on
$(A,B,C,H,U,V)$ as in the momentum basis, $u,v\le1$ and
$a+b+c+h+u+v\ge8$, the coefficient of $M$ is regular at $d=4$.
It vanishes if either photon power is below one. Otherwise, evaluate

$$
 L(a,b,c,h)=[A^{a-1}B^{b-1}C^{c-1}H^{h-1}]
 \log\left(1-A-\frac{B+C-BC-A}{H}\right)
$$

in ascending powers of $A,B,C,H^{-1}$. The answer is $3/4$ times
$L(a,b,c,h)+L(h,b,c,a)+L(b,a,h,c)+L(c,a,h,b)$.

⟨1⟩1. With $P=4\det\operatorname{Gram}(p,q,r)$ the measure is proportional
to $P^{-\epsilon}$. Take residues on $B,C,U,V$ and add the opposite choice
$A,H,U,V$, with the same normalisation by the first cut of $M$.
This prescription has the square symmetries, kills $T,N$ and equals 1 on
$M$. It kills scaleless pinches without an opposite pair or without both
photons. With the divergence hypothesis it therefore reads off the
coefficient of $M$ by the spanning reduction in the masters proof.
For the two-mass
sector we use the Schwinger dimension change of the masters proof also
on the cut. In Baikov coordinates the dimension change multiplies the
density by $P/4$ times the ratio of the two dimension-dependent
measure constants. The overall normaliser here is the **original**
dimension's cut of $M$ throughout. We assume continuation of these
dimension and numerator identities on the cut as part of the cut
hypotheses.

⟨1⟩2. The photon poles are simple, so set $U=V=0$. Now
$P=(A+H-B-C)(A+H-AH-B-C+BC)$. Put $A=tx,H=t(1-x)$,
$w=x(1-x)$, $0<x<1,0<tw<1$. Then $R=t^2(1-tw)$, with Jacobian $t$.
See `gram_cut` and `chart` in [Crossed.lean](Crossed.lean).
Select powers $p,q$ of $(B+C)/t$ and $(B+C-BC)/(t(1-tw))$
in the two negative binomial expansions. Besides the coefficient of
$B^{b-1}C^{c-1}$ in $(B+C)^p(B+C-BC)^q$ this gives
$(\epsilon)_p(\epsilon)_q/(p!q!)$ times

$$
 \mathrm B(-l-2\epsilon,1-q-\epsilon)
 \mathrm B(h+p+q-1+2\epsilon,a+p+q-1+2\epsilon),
 \qquad l=a+h+p+q-2 .
$$

Indeed $y=tw$ separates the two variables. Taking $a=h=p=q=0$ gives
the normaliser $1/\epsilon+O(1)$. Both cut powers $b,c$ must be positive.

⟨1⟩3. Each beta has at most a simple pole. For the second,
$a+h+2p+2q-2>0$ since $p+q\ge\max(b,c)-1$.
For the first, if both numerator gammas have poles then so does the
denominator. Hence $pq>0$ cannot survive. If $p>0,q=0$ then
$l=a+h+b+c-4>0$ and the first beta is regular, so this also vanishes.
For $p=0$, put $r=1-h$. At most one endpoint of the second beta
can contribute (`endpoint`). At the endpoint with $r\ge q$,
the residue is $(-1)^{r-q}\binom{a+q-2}{r-q}/2$.
The opposite endpoint interchanges $a,h$.

* ⟨2⟩1. For $q>0$, $l+q>0$. If $l<0$ the first beta is regular.
  Otherwise its residue is $-3\binom{l+q-1}{q-1}/2$ by the gamma
  poles. Multiply by $\epsilon/q$ from the binomial, divide by the
  normaliser and use
  $$
  \frac1q\binom{l+q-1}{q-1}\binom{a+q-2}{r-q}
   =\frac1r\binom rq\binom{a+q-2}{r-1}.
  $$
  Both sides agree by factorial cancellation since $l=a+q-r-1$.
  This is precisely $3/4$ times the term from expanding
  $-(B+C-BC-A)^r/(rH^r(1-A)^r)$. If $l<0$, the required $A$ degree
  is too low in this expansion.
* ⟨2⟩2. For $q=0$, $b=c=1$ and $l=a+h-2>0$. The first beta tends
  to $-3/(2l)$. For $r>0$ use
  $\binom{a-2}{r}/l=\binom{a-2}{r-1}/r$, giving the $q=0$ term of
  the same power. For $r=0$ this gives $-3/(4(a-1))$, the coefficient
  of $3\log(1-A)/4$. Thus both cases are regular after normalisation.

⟨1⟩4. Sum the two endpoints of both cuts. In particular every term of
$L$ requires
$$
 b,c\ge1,\qquad h\le1,\qquad b+h\le2,\quad c+h\le2 .
$$
This bounded degree in **two different scalings** is the compression
used below. QED.

## 2. A finite source for all orders

**Claim.** The 1,043 terms generated by [source.py](source.py), with one
radial density and one angular series left unevaluated, suffice for
$L$ at all $n\ge2$. Only the projected observable has this truncation.

⟨1⟩1. In the background expansion every photon power is at most one.
Under high-momentum scaling a propagator at field order $i$ has degree
at most $-1-2i$, and a phase derivative pair removes two more degrees.
This follows directly from the radial powers and derivatives in
[the momentum derivation](../background/README.md). Thus the sum of
the six powers is at least $4+2n$. Angular averaging is regular at
$d=4$ on these polynomials. To see it, rotate an orthonormal frame for
the three independent momenta one column at a time. Even spherical
moments in a residual space of dimension $D$ have denominators
$D(D+2)\cdots(D+2k-2)$, from repeated traces of the invariant symmetric
tensor. Here $D=d,d-1,d-2$. Odd moments vanish. The Gram coefficients
of the original vectors are independent of $d$. This argument works
on generic triples and extends polynomially. By §1 we can therefore
specialise the tensor algebra to four dimensions **for this projection**.

⟨1⟩2. In cyclic order write the four denominators as $A,B,H,C$, paired
for the phase as $(0,1),(2,3)$. This just names the routed momenta
in cyclic order with opposite corners $A,H$. All four choices of the
large variable give the same total. Rotation by two preserves the pairs.
Reversal exchanging both pairs' endpoints reverses the sign of the
phase generator. Transpose the trace and conjugate the transposed
gammas to their negatives. The spin bivector changes sign, and commuting
the resulting inverse spin rotation past the slash sends $1+tJ$ to
$1-tJ$ on its vector (rotation by $-2\arctan t$). Negating all momenta
absorbs the slash signs. Thus reversal changes $w$ to $-w$ throughout
and even orders agree. The two permutations act transitively.
We use just one orientation and the overall factor $4\cdot3/4=3$.

⟨1⟩3. Use $w=ib$ and change each proper time $s_i$ to
$x_i=\tan(ws_i)/w$. The scalar measure becomes
$dx_i\,e^{-D_i x_i}W(x_i)$ where
$$
 W(x)=\frac{\exp(x-\arctan(wx)/w)}{1+w^2x^2},
 \qquad D=(A,B,H,C).
$$
All manipulations are coefficientwise near $w=0$. In the spin polynomial
from `background/integrand.py`, use $t_i=w x_i$ and $J^2=-1$.
Each vector occurs at most once in a spin term.

⟨1⟩4. Apply $\exp(-w\partial_i J\partial_j/2)$ to each ordered Gaussian
pair. With $f=(1-w^2x_i x_j)^{-1}$ this adds
$$
 f^2 \exp[-w^2 x_i x_j f(x_i k_i^2+x_j k_j^2)
           -2w x_i x_j f k_i J k_j] .
$$
Replace the original vector slots by means
$f(k_i+w x_j J k_j), f(k_j-w x_i J k_i)$, also allowing their joint
contraction $-w f J/2$ once. For example, introduce two linear sources
in the exponent. The differential Gaussian has off-diagonal covariance
$-wJ/2$ and its transpose. Multiplying its covariance by twice the
diagonal width gives a matrix squaring to $w^2x_i x_j I$.
Inverting identity plus that matrix gives the displayed determinant,
means and cross covariance by completing the square. No same-slot
covariances enter. `contract` reuses the gradient rule on the spin
polynomial alone. `means` expands the two linear substitutions.

⟨1⟩5. Set $U=V=0$ in scalar products after differentiation. Adjacent dots
are $(D_i+D_j-2)/2$. For opposite dots use the two other denominators.
A self-dual $J$ is a uniform unit vector in the three self-dual
directions in the rotational average. The corresponding vector $L_{ij}$
for $k_iJk_j$ has pairings
$$
 L_{ij}\cdot L_{kl}=(k_i\cdot k_k)(k_j\cdot k_l)
                     -(k_i\cdot k_l)(k_j\cdot k_k).
$$
The extra oriented four-volume vanishes because the four momenta have
rank at most three. In particular $L_{01}^2=-(A-B)^2/4$ and
$4L_{01}\cdot L_{23}=(A-B)(C-H)$ (`angular_square`, `angular_cross`).
Retain $P=-2wx_0x_1 f L_{01}$ in the exponential. Its average is
$S(P^2)=\sum_{m\ge0}(P^2)^m/(2m+1)!$ by the uniform coordinate on
$[-1,1]$. Each other angular slot is a directional derivative. For
its first vector $L$, either pair it with $P$ giving $2L\cdot P$, or
with one other slot $K$ giving $2L\cdot K$ and removing that slot.
Each choice increases the derivative of $S$ once. This product rule
gives `sphere`.

⟨1⟩6. Give $B,H,C$ weights $(-1,0),(-1,-1),(0,-1)$ respectively and
$x_1,x_2,x_3$ their negatives. All other scalar variables have weight
zero before expanding the two $f$ factors. Integrating a time monomial
$x_i^t$ gives $t!/D_i^{t+1}$. Thus §1 requires both weights at most zero
before integration. Every spin dot costs at most one unit in each
weight, with at most two dots. The same bound holds for angular slots
after averaging. Indeed two slots give a quadratic polynomial and
pairing a slot with $P$ has the extra $x_1$. In the second weight
$L_{01}\cdot L_{ij}$ is at most linear in $H,C$ by the dot formulas
(the case $ij=23$ uses the cross identity). Each extra $L_{23}$
comes with $x_2 x_3$ so costs at least one **positive** second unit.
Powers of $P^2$ have nonnegative weights by the square identity.

* ⟨2⟩1. Consequently stop the second angular exponential at degree two.
  The two scalar exponent corrections in ⟨1⟩4 have positive first
  weight, so also stop at degree two. For $i=1,2,3$ only
  $1-w^2x_i^2$ from $W(x_i)$ can survive. All factors omitted at an
  intermediate truncation have weights too high even allowing the two
  spin dots. Expanding means only adds nonnegative time weights.
* ⟨2⟩2. No term has a surplus of more than two $H$ powers over $x_2$
  powers. This follows by the same dot bound with only $H$ assigned
  negative weight. Pairings with $L_{01}$ are at most linear in $H$,
  and $P^2$ is independent of it. Hence $h\ge-1$ after integration.
  In particular $a\ge1$ by the total degree bound (`degree_bound`).

The result is a fixed polynomial in times, denominators, $w$, the two
inverse determinants and the derivative marker for $S$. Only $W(x_0)$
and the indicated derivatives of $S$ remain outside it. QED.

## 3. From the finite source to one hyperbolic function

**Claim.** The angular sums in the table below are exact for every
index $k\ge0$, giving the boxed result. Their verification is finite.

⟨1⟩1. Write a source monomial as
$x_0^x x_1^y x_2^p x_3^z A^a B^b H^h C^c w^v f^F g^G S^{(D)}(P^2)$
with its rational weight implicit. Here $f,g$ are the two inverse
factors in §2. Use $m$ for the index in $S^{(D)}$, $i,j$ for the
additional powers in the expansions of $f^{F+2m},g^G$, and $l$ for
the $A$ degree selected from $(B-A)^{2m}$. Define

$$
 k=m+i+j+v/2,\quad r=h-p-j,\quad b'=y+i+1-b+l,
 \quad c'=z+j+1-c,\quad d=a+l,\quad X=x+i+2m.
$$

Every surviving source has even $v$. By §2 and `truncate`,
$i,l\le2,j\le1$, $0\le r\le2$ and $1\le b',c'\le r+1$.
After the three elementary Laplace integrals the coefficient of
$b_{\rm field}^{2k} x_0^X A^d$ multiplying the remaining radial density is

$$
 (-1)^{k+m+l}
 \frac{(m+D)!\,(2m+y+i)!\,(p+j)!\,(z+j)!}{m!\,(2m+2D+1)!}
 \binom{2m}{l}\binom{F+2m+i-1}{i}\binom{G+j-1}{j}.
$$

Indeed $P^2=-w^2 x_0^2x_1^2f^2(A-B)^2$. Differentiating $S$ gives
the first factorial ratio, and $w^{2k}=(-1)^k b_{\rm field}^{2k}$.
Hereafter $b$ denotes the field again.

⟨1⟩2. Let $t$ be $X$ plus the degree in $x_0$ supplied by $W(x_0)$.
The final Laplace integral and logarithmic projector give
$t! L(t+1-d,b',c',1-r)$. For $r=0$ this is
$-t!/(t-d)=-\sum_{i=0}^d d^{\underline i}(t-1-i)!$
by repeatedly using `factorial_split`. For $r=1,2$ the formula in
§1 is a polynomial of degree at most one in $t+1$.
Indeed its only binomial involving $t$ is
$\binom{t+q-d-1}{r-1}$. The top is nonnegative by §2 and
`degree_bound`. Write this linear polynomial as $u+v(t+1)$.
One obtains $u\,t!+v\,(t+1)!$. Thus all shifts of the factorial
translate directly to the same shifts of $X$ in the radial integral.
Although some shifted initial powers are negative, after selecting
$n\ge2$ every integrated exponent is nonnegative. Substituting
$x_0=\tanh(bs)/b$ back is legitimate coefficientwise. For example
the boundary term for a change of variable of an $x_0^j$ density at
order $b^l$ vanishes at zero when $l+j+1>0$, as here.

⟨1⟩3. Collect the coefficient $c_{J,k}$ of
$b^{2k} x_0^{2k-J}$ according to the shifted $X$.
It is the following **linear combination** of the column headings.

| $J$ | $1$ | $1/(2k+1)$ | $1/(2k-1)$ | $1/(2k-3)$ | $[k=0]$ | $[k=1]$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | -32 | 24 | 0 | 0 | 0 | 0 |
| 1 | 32 | 80 | -32 | 0 | -168 | 0 |
| 2 | 0 | 96 | -96 | 0 | -184 | 72 |
| 3 | 0 | 48 | -64 | 16 | $-320/3$ | 64 |

* ⟨2⟩1. [certificate.py](certificate.py) generates these identities
  from ⟨1⟩1–2. Each summand starts at $k=i+j+v/2+\lceil l/2\rceil$.
  Thereafter it is rational in $2k$ by factorial cancellation.
  The common denominator divides
  $(2k-5)(2k-3)(2k-1)(2k+1)$, nonzero at every integer $k$.
  Subtract the table and clear these factors. All residuals vanish
  for $0\le k<5$. For $k\ge5$ all rows are active and every
  polynomial coefficient vanishes. The check constructs 1,608 signed
  summands including the subtracted table. It never extrapolates
  from sample values.
* ⟨2⟩2. [replay.py](replay.py) groups terms with identical starting
  index and identical factors after clearing and multiplying by 3.
  For these four integer lists the generated Lean theorems
  `angular0` through `angular3` establish cancellation at arbitrary
  $k$. The proof expands products of linear factors and uses the
  evaluation homomorphism on the common tail (`tail`, `sound`).
  These are kernel computations via `decide`.

⟨1⟩4. Put $t=bs$, $y=\tanh t$, $H=\coth t$ and
$F_J(t)=\sum_k c_{J,k}y^{2k-J}$. The sum of the first column before
multiplication by $y^{-J}$ is $\cosh^2 t$. The next three give
$t/y,-1+ty,-1/3-y^2+t y^3$ from $\operatorname{arctanh}(y)=t$.
The table and $H'=1-H^2$ therefore give (`functions`)

$$
\begin{aligned}
 F_0&=-32\cosh^2 t+24tH,\\
 F_1&=16\sinh(2t)-104H+48t-80tH',\\
 F_2&=48tH''-16+88H',\\
 F_3&=-8tH'''-24H''.
\end{aligned}
$$

The single orientation before the factor 3 is the coefficient of
$b^{2n}$ in $\int_0^\infty e^{-s}\sum_J b^J F_J(bs)\,ds$.
At this order each term is a multiple of $s^{2n-J}$ with
$2n-J\ge3-J$. Integrate by parts $3-J$ times to replace the sum by
$b^3(F_0'''+F_1''+F_2'+F_3)$. By `by_parts` the parentheses equal

$$
 -16tH'''-80H''-64\sinh(2t).
$$

⟨1⟩5. Extract $t^{2n-3}$ and multiply by $3(2n-3)!$.
The $H$ terms contribute $-96(n+1)(2n-1)!h_n$, the last term
$-24\cdot4^n$ (`final_coefficient`). In the momentum basis only
$M$ contributes $G$, since $T$ is rational and the $N$ dimension
shift uses just $1,\mathcal B$ in the series proof. The mixed master
has leading $G$ coefficient $1/(3\epsilon^3)$ after gamma
normalisation. This proves the claimed conversion and cancellation
(`cancellation`). QED.

**Proof boundary.** Lean verifies the local algebra, degree implications,
the polynomial-checking algorithm, all four generated integer identities
and the final simplification. The analytic cut hypotheses, Clifford
and Gaussian input, expansion and grouping of the integer rows,
and correspondence of Python to the derivation are outside those
theorems. [checks.py](checks.py) independently projects the saved
signed momentum integrands through eight photons. It also checks
the hundred-photon formula against the value first computed with
the unsummed $W$ recurrence
$W_0=1$, $[w^{2j}]W=\sum_i a_i(x^{i+3}/(i+3)-x^{i+2})$
if $[w^{2j-2}]W=\sum_i a_i x^i$ (differentiate the density).
The tests corrupt a source coefficient and both a finite exception
and an all-order column. An unsupported multiplicity, failed check
or interrupted run gives no certificate.
