# A worldline check of the lower-loop inputs

The three-loop mass correction needs two coefficients invisible to a
two-loop pole or finite test. This calculation gets both from the Green
functions on **one spinor circle**, with a single photon joining two
points for the two-loop term. It uses neither the momentum-space sunset
nor a position-space electron propagator.

From the repository root run

```bash
python3 -B research/qed/worldline/worldline.py 2
python3 -B research/qed/worldline/worldline.py 50
bash research/qed/worldline/check.sh
```

[The producer](worldline.py) and [the small oracle](oracle.py) use Python
3.10+ and its standard library. The [full check](check.sh) also runs
[Lean Std](Worldline.lean) with the repository toolchain through elan and
[compares](checks.py) with the neighbouring calculations. For just the
local Python tests run `python3 -B research/qed/worldline/checks.py Worldline`.

## Contract and results

Use the [matching convention](../matching/README.md) for the local 1PI
action with one closed electron loop. Set $d=4-2\epsilon$ with four
physical external directions, $\operatorname{tr}1=4$ on spinors,
$a=\alpha/\pi$ and $R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon)$.
Strip $-m^4a^{L-1}R^L/(8\pi^2)$ at loop order $L$. In two Euclidean
planes set $x=(eB/m^2)^2$, $y=(eC/m^2)^2$. On the equal-field slice use
$z=4x=4y$. The bare coefficients at one and two loops are $U$ and $V$.

`batch(N, planes=2, depth=1)[n]` returns two tuples of exact fractions
for every $2\le n\le N$. Their inclusive orders in $\epsilon$ are
$0,\ldots,\text{depth}+1$ and $-1,\ldots,\text{depth}$. The default
projection is $[z^n]$. Use `planes=1` for $[x^n]$ at $y=0$. The two
entries of `quartic()` are the first two rows below. Only `finite(n,pair)`
adds the one-loop mass insertion.

| Projection | $U_0,U_1,U_2$ | $V_{-1},V_0,V_1$ | On-shell two-loop finite |
|---|---|---|---|
| $x^2+y^2$ | $-1/45,-1/45,0$ | $1/15,73/810,323/9720$ | $-8/81$ |
| $xy$ | $1/9,1/9,0$ | $-1/3,-107/324,169/486$ | $199/324$ |
| $z^2$ | $1/240,1/240,0$ | $-1/80,-3/320,671/25920$ | $5/192$ |
| $z^3$ | $-1/1008,-11/6048,-1/1008$ | $1/168,263/20160,827/115200$ | $-7/960$ |

Both raw triples agree exactly with the [independent equal-field
calculation](../twoloop/diagonal.py) at **all 49 orders** through
100 photons. The tests also compare both projections through $V_4$ at
$n=2,3,4,5$ with the [two-plane calculation](../twoloop/sunset.py).
These are finite computations. The formula below applies at every $n$
under its stated assumptions.

## Claim and hypotheses

**Claim.** For either projection, the finite sum in ⟨1⟩4 determines
the stripped bare series to any requested nonnegative depth, with at
most a simple pole. Together the two projections determine the complete
quartic polynomial. At fixed $eF$ they give the on-shell shifts $40/9$
and $1315/252$.

**Analytic inputs.** Assume the dimensionally regulated spinor
worldline representation in Feynman gauge, including its partial
integration, contact prescription and antiperiodic fermions. Use
[Körs and Schmidt (44), (46)–(50)](https://arxiv.org/pdf/hep-th/9803144#page=9)
and the bosonic Green function of
[Dunne and Schubert (3.2)–(3.3)](https://arxiv.org/pdf/hep-th/0205004#page=7).
Their regulator symbols need translation. For example, the increment
$d-4$ in Körs and Schmidt is $-2\epsilon$ here. Use the Euclidean
continuation, defining weak-field coefficients by
expansion at fixed order and analytic continuation of the resulting
integrals. Take the elementary gamma and beta integrals and recurrences
as given. The final on-shell comparison uses the [one-loop pole mass
and background Ward assumptions](../twoloop/README.md#15-fix-the-finite-subtraction-from-the-pole-mass).
The calculation omits the vacuum, Maxwell and reducible terms.

### ⟨1⟩1. Fix the sign and trace before expanding

**⟨2⟩1.** Measure proper times in units $m^{-2}$. Let $T$ be the
electron time, $Tq$ the photon time, and take the oriented interval
$u=(\tau_a-\tau_b)/T$ modulo one with $0<u<1$. Translation on the
circle supplies $T^2\,du$ from the two attachments. Write

$$
t=1-2u,\quad k=u(1-u)=(1-t^2)/4,\qquad
v=TeB/m^2,\quad X=v^2,\quad H=v\coth v .
$$

Let $l=1,2$ count equal nonzero planes, $r=2l$, $h=d-r$ and
$P=H^l$. For one plane $h$ includes the unexcited physical pair.
For two planes it is precisely $-2\epsilon$.

**⟨2⟩2.** On an eigenvalue $v$ of $ieFT$ in mass units, the cited
Green functions give the following quantities. The eigenvalue $-v$
uses the same formulas with reversed argument.

$$
\begin{aligned}
c&=-\mathcal C_{ab}/(2T)
   =\frac{\cosh v-\cosh(tv)}{2v\sinh v},\\
g&=\dot{\mathcal G}_{Bab}=1/v-e^{-tv}/\sinh v,
&g_0&=1/v-\coth v,\\
f&=\mathcal G_{Fab}=e^{-tv}/\cosh v,
&f_0&=-\tanh v .
\end{aligned}
$$

The coincident derivatives use the symmetric limit. Spectators have
$(c,g,g_0,f,f_0)=(k,t,0,1,0)$. Removing $T$ from the photon matrix,
its inverse has eigenvalues $I=(q+c)^{-1}$ and $J=(q+k)^{-1}$.
The two determinants in (46) give $P\,T^{-d/2}I^l J^{h/2}$.

**⟨2⟩3.** Use the last trace numerator

$$
L=(g_0-g)(g-g_0+2 f_0)+f^2-f_0^2 .
$$

The typeset [Körs–Schmidt (46)](https://arxiv.org/pdf/hep-th/9803144#page=10)
has $2\mathcal G_{Faa}$ in this bracket.
[Dunne–Schubert (3.21)](https://arxiv.org/pdf/hep-th/0205004#page=11)
displays $\mathcal G_{Faa}$. We use (46) throughout. At $t=s=\pm1$,
$g=g_0+s$ and $f=1+s f_0$ on the chosen interval, so
$f^2=(f_0+s)^2$. Replacing 2 by $b$ leaves $(2-b)s f_0$ in $L$
(`coincidence`). This is odd in $v$. Averaging the pair hides this
endpoint failure. The direct oracle also finds that $b=1$ changes the
$z^2$ pole to $-1/480$. This check concerns substitution into this
integrand alone.

**⟨2⟩4.** Equation (46) starts with $+e^2/[2(4\pi)^d]$.
The measure $T^{-1-d/2}dT$, photon time $T\,dq$, attachments in
⟨2⟩1, determinant in ⟨2⟩2 and one inverse $T^{-1}$ give
$e^{-T}T^{1-d}dT\,dq\,du$. After stripping the two-loop factor
the numerical ratio is
$[e^2/(2(4\pi)^4)]/[-a/(8\pi^2)]=-1/16$, with
$1/\Gamma(1+\epsilon)^2$ still to include. At one loop (44) gives
$e^{-T}T^{-1-d/2}P\,dT$ with ratio $+1/\Gamma(1+\epsilon)$.
There is no second factor from ordering the attachments.

### ⟨1⟩2. Collapse the paired eigenvalues

**⟨2⟩1.** Let $G,F$ denote the even parts of $g,f$ in $v$.
From ⟨1⟩1.2,

$$
G=\sinh(tv)/\sinh v,\quad F=1-2Xc/H,\quad
g=g_0+G+2vc,\quad f=F-vG/H,\quad f_0=-v/H .
$$

Using $\cosh^2(tv)-\sinh^2(tv)=1$ gives $G^2=1-4Hc+4Xc^2$.
Thus, with $Q=H-X/H$, the paired contractions are
$G^2-F^2=-4Qc(1-Xc/H)$ and $\langle L\rangle=4QcF$
(`paired_trace`). Differentiation gives $tG=(1-4k)\partial_k c$
including the polynomial continuation at $t=0$.

**⟨2⟩2.** The two products of traces in (46) give
$(rG+ht)(rGI+htJ)-(rF+h)(rFI+hJ)$. The last trace adds
$r\langle L\rangle I+4khJ$. Multiply by $P$ and collect terms
(`split`, `active`). The result is

$$
 I(A+hB)+J\,[h(B+D)-h^2D],\qquad
 \begin{aligned}
 A&=\begin{cases}
 -8(H^2-X)c & l=1,\\
 16(H^2-X)c(-3H+2Xc)&l=2,
 \end{cases}\\
 B&=rP[(1-4k)\partial_k c-1+2Xc/H],\qquad D=4kP .
 \end{aligned}
$$

Here $B,D$ are trace labels. The factors $I^lJ^{h/2}$ in the
determinant still multiply this expression. Setting $h=0$ at two
planes before integration changes the finite answer.

### ⟨1⟩3. Prove the endpoint bound before taking moments

**⟨2⟩1.** Put $S=\sinh(v)/v$, $\Delta=k-c$. Expand $SH=\cosh v$
and

$$
 [X^n](Sc)=\frac{1-(1-4k)^{n+1}}{2(2n+2)!}.
$$

The latter numerator needs one extra order in $X$. Since $S_0=1$,
subtracting $\sum_{i<n}S_{n-i}q_i$ from the right-hand side at order
$n$ gives the unique quotient row $q_n$ (`solve_iff`). In $Sc$ the
coefficient $[X^n k]$ equals $S_n$ and $[k^0]$ vanishes. Hence the
right-hand side for $S\Delta$ has only powers $2$ through $n+1$.
Division preserves these bounds by induction (`displacement_support`).
In particular $c=k+O(k^2)$ and $[X^0]\Delta=0$.

**⟨2⟩2.** Each row of $A,B,D$ at order $n$ has support in $k^1$
through $k^{n+1}$ by ⟨1⟩2.2 and ⟨2⟩1. In $A$ the product $Xc^2$
has the required upper bound due to the extra $X$. In $B$ the
constant cancels because $[k]c=1$. Multiplication by $\Delta$ adds
at least one field pair, at least two powers of $k$, and at most
one more power of $k$ than the added field degree. By induction,

$$
 [X^n k^p]\,\Delta^j(A,B,D)\ne 0
 \quad\Longrightarrow\quad
 j\le n,\qquad 1+2j\le p\le n+1+j .
$$

This is `layer_support` for each entry, with `beta_index` giving
$j\le i=p-1-j\le n$. All cancellations needed at the endpoints
therefore occur **before** integrating any monomial.

**⟨2⟩3.** In ⟨1⟩2.2 write $I=J/(1-J\Delta)$. Including the determinant,
the active and spectator weights multiply $J^{d/2+1}$ by
$(1-J\Delta)^{-l-1}$ and $(1-J\Delta)^{-l}$ respectively.
The coefficients of $(J\Delta)^j$ are $a_j=\binom{l+j}j$ and
$b_j=\binom{l+j-1}j$ by successive summation (`cancellation`,
`photon_weights`). Define

$$
 T_{nij}=[X^n k^{i+1+j}]\Delta^j
 \left\{a_j(A+hB)+b_j[h(B+D)-h^2D]\right\}.
$$

This has degree at most two in $\epsilon$ (`cell_weight`).

**⟨2⟩4.** The producer strips $Xk^2$ from $\Delta$ and $k$ from
each initial trace after checking ⟨2⟩1–2. In layer $j$ the row
index is $n-j$ and column $s$ stores $p=1+2j+s$, giving $i=j+s$.
Multiplication by $\Delta/(Xk^2)$ and dropping the last field row
therefore produces exactly the next layer. For each polynomial
convolution, lifting to the least common multiple of the product
denominators and dividing out the final common gcd preserves every
rational coefficient. Only neighbouring layers need coexist. For a
cutoff $N$, with $L=N-j$, a block needs at most $(L+1)(L+2)/2$
rational entries. Summed over the layers this allows
$\binom{N+3}{3}$ positions per trace, or 23,426 at $N=50$, including
zero entries. Multiplication costs $O((L+1)^4)$ integer operations
by the two field and two polynomial indices. The total is $O(N^5)$
arithmetic operations at fixed Laurent depth and $O(N^2)$ stored
coefficients, excluding integer bit lengths.

### ⟨1⟩4. Integrate and retain the evanescent terms

**⟨2⟩1.** Change to $w=k/(q+k)$. Combining $dq=k\,|dw|/w^2$
with $J^{d/2+1+j}k^{i+1+j}$ from ⟨1⟩3.3 gives
$k^{i-1+\epsilon}w^{1+j-\epsilon}|dw|$. With ⟨1⟩3.2, both
$u$ endpoints and both $w$ endpoints are integrable throughout
$0<\Re\epsilon<1$. The radial factor is
$T^{2n-3+2\epsilon}e^{-T}$ at two loops and
$T^{2n-3+\epsilon}e^{-T}$ at one, also integrable for $n\ge2$.
Thus every coefficient requires only a finite sum of absolutely
convergent integrals on this strip.

**⟨2⟩2.** The photon integral gives $1/(2+j-\epsilon)$. Put the
gamma factors of ⟨1⟩1.4 into the normalized endpoint moment

$$
 M_i=\epsilon\,\mathrm B(i+\epsilon,i+\epsilon)
 \frac{\Gamma(1+2\epsilon)}{\Gamma(1+\epsilon)^2},\qquad
 M_0=2,\qquad M_{i+1}=\frac{i+\epsilon}{4i+2+4\epsilon}M_i .
$$

The initial value and recurrence follow from the beta quotient.
With $s_n=1$ for one plane and $s_n=4^n$ for two, radial integration
in ⟨2⟩1 now gives, using rising factorials,

$$
 \boxed{\begin{aligned}
 U_n &= \frac{(1+\epsilon)_{2n-3}}{s_n}[X^n]P,\\
 \epsilon V_n&= -\frac{(1+2\epsilon)_{2n-3}}{16s_n}
 \sum_{j=0}^n\sum_{i=j}^n
 \frac{M_i T_{nij}}{2+j-\epsilon}.
 \end{aligned}}
$$

These rational expressions continue the coefficients to a punctured
neighbourhood of zero. For any requested depth $b\ge0$, compute
$U_n,\epsilon V_n$ through degree $b+1$. Every product entry uses
only earlier or equal degrees. Division by $c+s\epsilon$, $c\ne0$,
has unique successive entries $(x_j-s q_{j-1})/c$ with $q_{-1}=0$.
This proves termination and completeness at finite cutoff. Invalid
cutoffs, plane counts, depths, support and pole checks fail explicitly.
Resource exhaustion supplies no conclusion.

For the three coefficients needed by matching, `Jet.through_two` and
`Jet.over_iff` prove truncation and division. Given an additive angular
integral satisfying the two moment recurrences and initial value
(`Moments`), `beta_rule`, `monomial_rule`, `angular_rule` and `bare_rule`
lift the monomial evaluation to any supplied polynomial expansion.

**⟨2⟩3.** Only $(i,j)=(0,0)$ can contribute a residue by ⟨1⟩3.2
and `Jet.regular_rows`. Expanding ⟨1⟩1.2 one more endpoint order gives
$c=k+(1-H)k^2+O(k^3)$. Set $L_*=H^{l-1}(H^2-X)$. The coefficients of
$k$ in $(A,B,D)$ are
$(4r(1-r)L_*,-2r(L_*+P),4P)$ by ⟨1⟩2.2. Since
$vH'=H-H^2+X$, $r[X^n]L_*=(r-4n)[X^n]P$. Thus
$T_{n00}=4(1-d)(d-4n)[X^n]P$ (`endpoint`). At zero regulator,
$M_0/2=1$, so $V_{-1}=-3(n-1)U_0$ (`integral_regular`,
`all_orders_pole`). This check fixes the relative sign while leaving
the finite terms to be tested separately.

### ⟨1⟩5. Check the two quartic invariants and the matching sensitivity

**⟨2⟩1.** For hand reproduction, ⟨1⟩3.1 gives
$H=1+X/3-X^2/45$ and $c/k=1-kX/3+k(1+2k)X^2/45$ through $X^2$.
For one active plane, the rows below are $45[X^2]\Delta^j(A,B,D)$
divided by $k^{1+2j}$.

| $j$ | $A$ | $B$ | $D$ |
|---|---|---|---|
| 0 | $-24-48k-16k^2$ | $-8+16k-48k^2$ | $-4$ |
| 1 | $48+56k$ | $8+96k$ | $16-8k$ |
| 2 | $-40$ | $-40$ | $20$ |

For example, $h=2$ at zero regulator. At $j=0,k^0$ the combination
in ⟨1⟩3.3 gives $(-24+4(-8)-2(-4))/45=-48/45$. Multiplying by
$-1/16$ gives the pole $1/15$. The remaining entries use
$M_1=\epsilon/(1+2\epsilon)$ and
$M_2=M_1(1+\epsilon)/(6+4\epsilon)$ in ⟨1⟩4.2.
`quartic_seeds` checks the Taylor input and `quartic_rows` checks
both projections as polynomial identities in $k,w,\epsilon$.
`quartic_bare` evaluates them with the moment rule.

**⟨2⟩2.** Reflections and exchange of the planes leave a quartic
$A_4(x^2+y^2)+B_4xy$. Its pure value gives $A_4$ and its
$z^2$ entry gives $(2A_4+B_4)/16$. This proves the first two
rows of the results table (`quartic_inputs`). With $p=4-4n$ the
one-loop mass insertion adds
$(p-2\epsilon)[-3/(4\epsilon)-1/(1-2\epsilon)]U$.
The pole cancels by ⟨1⟩4.3. In the continued invariants
$\mathcal X=2(x+y)$ and $\mathcal Y^2=-16xy$, the two coefficients
are $A_4/4$ and $(2A_4-B_4)/16$ (`project`). The finite ratios to
one loop are $40/9$ and $1315/252$ (`shifts`).

**⟨2⟩3.** At three loops, perturbing $U_2,V_1$ by $\delta U,\delta V$
changes the rational finite mass correction by
$9p^2\delta U/32-3p\delta V/4$, with both pole slots unchanged.
This follows by the Cauchy product in the [matching rule](../matching/README.md)
with leading mass coefficients $-3/4,9/32$ (`sensitivity`).
The tests apply each perturbation separately at $n=2,3,4$.

**⟨2⟩4.** A concrete error passes both lower-loop finite tests and
three-loop pole checks. Drop only the quadratic spectator term on the
equal-field slice. This adds $4\epsilon^2 b_j D$ inside the brackets
in ⟨1⟩3.3. By ⟨1⟩4.3 only $i=j=0$ survives through the matching
window. Its change is $16\epsilon^2[X^n]P$ since $D=4kP$. Thus
$\delta V_1=-U_0$ with all earlier entries unchanged
(`spectator_regular`, `spectator_shift`). By ⟨2⟩3 the error in the
three-loop finite mass correction is $3pU_0/4=V_{-1}$. The oracle
test drops the quadratic term before integration at $n=2,3$.
**QED.**

## Independent implementation checks and scope

[The oracle](oracle.py) computes $g$ and $g_0$ from signed exponential
series, keeping the extra $v^{2n+1}$ before division by $v$. It evaluates
the three original traces at $d=4,6,8$ and interpolates the quadratic
in $\epsilon$. It uses the complementary photon coordinate $1-w$ and
integrates the Lagrange basis by log derivatives of gamma products.
At orders 2 and 3 it checks the rays $(B,C)=(1,0),(1,1),(1,2)$ up to a
common field. For unequal fields each inverse contributes a factor
$w(k-c_b)/k$ per geometric step with the same bound as ⟨1⟩3.2. The
products of traces contain even powers of $t$ with degree at most
$n+1$ in $k$ at field order $n$ before the common $k$ is removed.
Thus degree $n$ in each interpolation variable suffices. The two
symmetric monomials at each tested order fix the unequal-ray prediction.

Lean proves the named algebraic steps and the quartic values conditional
on the worldline and moment inputs. The Green functions, determinant,
proper-time integrals, analytic continuation and physical renormalization
are hypotheses. The all-order convolution theorem assumes the stated
initial support. The Python integer implementation and interpolating
oracle are tested, with no formal correspondence proof to Lean. The
49 comparisons verify the lower-loop inputs only. They supply no
independent three-loop integral.
