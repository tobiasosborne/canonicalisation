# Self-dual spinor QED through two loops

**One closed electron loop, local 1PI vertices, leading low energy.**
The [49 exact rows](coefficients.csv) run from four to one hundred photons.
They use the [programme's conventions](../../../docs/qed-programme.md).
For the physical mass $m$, charge magnitude $e$ at zero momentum and
$\alpha=e^2/(4\pi)$, put

$$
a=\alpha/\pi,\qquad
z=\frac{e^2 F_{+\mu\nu}F_+^{\mu\nu}}{m^4}
  =4(ef/m^2)^2,\qquad
\frac{\mathcal L^{(1)}+\mathcal L^{(2)}}{m^4}
\sim\frac1{\pi^2}\sum_{n\ge2}(A_n+aB_n)z^n .
$$

| $n$ | photons | $A_n=\pi^2 c_n^{(1)}$ | $B_n=(\pi^2/a)c_n^{(2)}$ |
|---:|---:|---:|---:|
| 2 | 4 | $-1/1920$ | $-5/1536$ |
| 3 | 6 | $1/8064$ | $7/7680$ |
| 4 | 8 | $-1/11520$ | $-2221/3225600$ |
| 5 | 10 | $1/8448$ | $317/322560$ |
| 50 | 100 | [last row, column 2](coefficients.csv#L50) | [last row, column 3](coefficients.csv#L50) |

At 100 photons the controls are $c_{50}^{(1)}=A_{50}/\pi^2$ and
$c_{50}^{(2)}=a B_{50}/\pi^2$. The CSV header is `n,A_n,B_n`.
Each field after $n$ is a reduced fraction with positive denominator.
The coefficients include the loop prefactors as indicated above.
External momenta, label factors and Fourier phases enter only when taking a vertex.

## Use and replay

Run these commands here with Python 3.10+ and the repository's pinned Lean 4.37.1.

```bash
bash check.sh
python3 -B coefficients.py 50 | tail -1
python3 -B replay.py coefficients.csv 50
```

[check.sh](check.sh) also accepts invocation by path from any directory. It uses
the standard libraries only and runs no repository build. [coefficients.py](coefficients.py)
takes the last $n$ inclusive. [replay.py](replay.py) checks the entire byte stream
against both Python derivations. [Series.lean](Series.lean) independently recomputes
the same CSV by a Riccati recurrence. A truncated prefix, duplicate, reordered
row, altered sign or noncanonical rational fails. A failed or interrupted run
certifies nothing. All orders below refer to **formal weak-field coefficients**.

For a labelled evaluation supply dotted spinors in the order of the
legs. These calls return the factors multiplying
$e^{2n}m^{4-4n}/\pi^2$ and $a e^{2n}m^{4-4n}/\pi^2$, respectively.

```python
from coefficients import coefficients
from helicity import labelled

_, A, B = next(coefficients(2))
legs = [(1, 0), (0, 1), (1, 1), (1, -1)]
print(labelled(legs, A), labelled(legs, B))  # -1/40 -5/32
```

## Claim and inputs

Let $\mathcal B_j$ be the Bernoulli numbers from $t/(e^t-1)$, with
$\mathcal B_1=-1/2$, and write $q_j=\mathcal B_{2j}/(2j)$ for $j\ge1$.
For every $n\ge2$,

$$
\boxed{A_n=\frac{q_n}{8(2n-2)},\qquad
 B_n=-\frac1{32}\left((2n-3)q_{n-1}
       +3\sum_{j=1}^{n-1} q_j q_{n-j}\right).}
$$

With all $2n$ momenta outgoing, use waves $A_i^\mu=\epsilon_i^\mu e^{+ik_i x}$,
$S=1+i(2\pi)^4\delta^4(\sum k_i)\mathcal M+\cdots$ for the connected matrix
element and the plus polarisation specified in ⟨1⟩5. The local part contributed by
these terms is

$$
\boxed{\mathcal M_{\rm loc}(+\cdots+)
 =\frac{e^{2n}m^{4-4n}}{\pi^2}(A_n+aB_n)
 (-2)^n n!\sum_{P}\prod_{\{i,j\}\in P}[ij]^2,}
$$

where $P$ ranges over **distinct unordered perfect matchings of the labels**.
The vertex with its Feynman-rule phase is $i\mathcal M_{\rm loc}$.

**Assumptions.** Use four-dimensional massive spinor QED, the leading term
when all external invariants are small compared with $m^2$, and analytic
continuation of the constant Euclidean self-dual field to the complex
Minkowski helicity eigenspace. Fix $x^0=-ix^4$, so $F^E_{34}=iF_{03}$.
With the orientation in ⟨1⟩4, the Euclidean representative
$F^E_{12}=F^E_{34}=f$ continues to the $+i$ eigenspace. Reflect the
third axis before continuing to the $-i$ waves of ⟨1⟩5. Indeed
$F_{03}=if$, $F_{12}=f$ then give $\widetilde F_{03}=f$ and
$\widetilde F_{12}=-if$. Parity invariance of massive spinor QED
preserves the scalar coefficient and $F\cdot F=4f^2$.
The following analytic results are inputs.

* The spinor determinant and the on-shell renormalised two-loop self-dual
  function in [Dunne and Schubert, (1.1), (1.5)–(1.7), (2.7)–(2.9)](https://arxiv.org/pdf/hep-th/0205004).
* Independently, the self-dual propagator reduction with a cutoff on
  **each** electron proper time and its on-shell mass subtraction in
  [Dunne, Gies and Schubert, (4.7)–(4.13), (4.23)–(4.25)](https://arxiv.org/pdf/hep-th/0210240#page=9).
* The standard large-positive-argument digamma expansion, Laplace moments
  and their first logarithmic derivatives. We expand at fixed order,
  with the vacuum and Maxwell terms removed. No convergence of the
  infinite weak-field series is required.
* For the analytic comparison of the two answers, Miki's identity
  [as proved by Dunne and Schubert, Theorem 1.2 and §2.1](https://arxiv.org/pdf/math/0406610#page=2).
  Neither executable generator uses this identity.

### ⟨1⟩1. Reduce the one-loop spin trace to a scalar kernel

**⟨2⟩1.** Put $x=ef/m^2$, $t=m^2T$, $y=xt$, $w=2x$, $\kappa=1/w$.
Self-duality gives $F^\mu{}_\rho F^\rho{}_\nu=-f^2\delta^\mu{}_\nu$.
The two oscillator factors in (1.1) have field parameters $f,-if$,
so $\tan(-iy)=-i\tanh y$ makes their product $C(y)^2$ for
$C(y)=y\coth y$. Equivalently, diagonalise the matrix in (2.7).
The closed-fermion sign, four spin components and squared Dirac operator
give $-4/2$ multiplying the heat-kernel factor $(4\pi)^{-2}$. Hence

$$
\pi^2G_1=-\frac18\int_0^\infty\frac{e^{-t}}{t^3}
 \left(C(xt)^2-1-\frac23(xt)^2\right)dt .
$$

**⟨2⟩2.** By the Bernoulli generating function,
$C(y)=y+2y/(e^{2y}-1)=1+\sum_{j\ge1}\mathcal B_{2j}(2y)^{2j}/(2j)!$.
Write $D_y=y\partial_y$. Differentiation gives
$C^2=y^2+(1-D_y)C$. For $n\ge2$ the coefficient of $(2y)^{2n}$
in $C^2$ is $(1-2n)\mathcal B_{2n}/(2n)!$.

**⟨2⟩3.** By ⟨2⟩1–2 and $(2y)^{2n}=z^nt^{2n}$, the remaining integral is
$(2n-3)!$. Multiplying by $-1/8$ gives $A_n$ as claimed.

**⟨2⟩4.** For a third executable path let $x_j=[(2y)^{2j+2}]C$.
The same differential equation gives

$$
(2j+3)x_j=\frac{\mathbf 1_{j=0}}4-\sum_{i=0}^{j-1}x_i x_{j-1-i}.
$$

Every dependency precedes $j$ and the divisor is nonzero. Thus each
finite prefix exists, is unique and agrees with all longer prefixes.
[Series.lean](Series.lean) proves this in `square_split`, `riccati_iff`,
`solution_riccati`, `riccati_unique` and `prefix_correct`.
The moment calculation is `properTime_extract`. **QED.**

### ⟨1⟩2. Extract the two-loop coefficient from the renormalised function

**⟨2⟩1.** From (1.5)–(1.7) of the first input,

$$
\xi=-\kappa\left(\psi(\kappa)-\log\kappa+\frac1{2\kappa}\right),
\qquad
\frac{\pi^2}{a}G_2=-\frac{z}{32}(3\xi^2-\xi').
$$

Indeed $-2\alpha/(4\pi)^3=-a/(32\pi^2)$ and $\kappa^{-2}=z$.
Here the prime differentiates with respect to $\kappa$.

**⟨2⟩2.** The digamma expansion gives
$\xi\sim\sum_{j\ge1} q_j w^{2j-1}$. In the square, the exponent
$2n-2$ requires $j+k=n$. Both orders of unequal summands occur.
In $-\xi'=w^2\partial_w\xi$, that exponent requires $j=n-1$ and
supplies $2n-3$. The outer $z$ in ⟨2⟩1 proves the formula for $B_n$.

**⟨2⟩3.** By ⟨1⟩1, $q_{j+1}=(2j+1)!\,x_j$.
`odd_square` and `differential_extract` in [Series.lean](Series.lean)
reduce the full Cauchy product and differentiation to the finite formula.
`row_correct` combines both loop orders for any input satisfying the
Riccati equation and any prefix of length at least $n$.
[coefficients.py](coefficients.py) instead multiplies the Bernoulli
generating series by $e^t-1$ and solves at successive odd exponents.
Through order $n$ both the Bernoulli and convolution loops need
$O(n^2)$ rational summands and $O(n)$ retained numbers. Integer size,
binomial evaluation and decimal output have additional costs. **QED.**

### ⟨1⟩3. Recompute from the two propagators and remove the cutoff

This route starts **before** the mass subtraction. It uses no digamma series
and no Bernoulli generator. We give the algebra in some detail because it
separates the UV test from the more sensitive finite mass test.

**⟨2⟩1.** In the second input (4.10)–(4.13), the spin trace gives
$-4 I_1+8 I_2$ with prefactor $\alpha^2 f^2/(4\pi)^2$. After dividing
by $m^4$ and multiplying by $\pi^2/a$ this prefactor is $x^2/64$.
Set $r=m^2/\Lambda^2$, $D=-\log r-\gamma$, and take $y=xt$ as in
⟨1⟩1. With $u$ the fraction of total proper time on one propagator,
$t\ge2r$ and $r/t\le u\le1-r/t$. Define

$$
S=(y/\sinh y)^2,\quad L=\log(\sinh y/y),\quad
U=CS,\quad V=UL,\quad W=SL,\quad
\ell=\log\frac{\sinh(x(t-r))}{\sinh(xr)} .
$$

**⟨3⟩1.** The $u$ integral of $\coth(yu)+\coth(y(1-u))$ is $2\ell/y$.
Divide that integrand by $\sinh y$ to obtain
$1/(\sinh(yu)\sinh(y(1-u)))$. The constant integrates to $1-2r/t$.

**⟨3⟩2.** Substitution into the two integrals and combination with their
spin weights gives the bare contribution, up to vacuum and Maxwell terms,

$$
\frac{x^2}{8}\int_{2r}^\infty e^{-t}
 \left[\frac{t-2r}{t^2}S(xt)+
 \frac{\ell}{x^2}\left(\frac{U(xt)}{t^3}+\frac{2S(xt)}{t^2}\right)\right]dt .
$$

**⟨2⟩2.** Write $J_j=[y^{2j}]J(y)$ for each kernel in ⟨2⟩1.
At fixed $n\ge2$, replace $\ell$ by $\log(t/r)+L(xt)$ and the lower
limit by zero when retaining the logarithm and constant as $r\to0$.
Indeed $\ell=\log((t-r)/r)+L(x(t-r))-L(xr)$.
The log difference is bounded by $2r/t$ on $t\ge2r$. For $j\ge1$ the
polynomial difference $(t-r)^{2j}-r^{2j}-t^{2j}$ is $O_j(rt^{2j-1})$.
The worst remaining power multiplying these relative errors is $t^{2n-3}$,
so all errors integrate to $o(1)$, including the $2r$ term and missing
lower interval. These bounds concern one coefficient at a time.

**⟨2⟩3.** Put $d=2n$, $p=d-3$, $K=p!/(8\cdot4^n)$,
$H_j=\sum_{i=1}^j1/i$. The log moment at power $p$ is
$p!(H_p+D)$ by the derivative of the gamma integral. Thus by ⟨2⟩1–2,

$$
\begin{aligned}
 A_n^{\rm cut}&=-K S_n,\\
 B_n^{\rm bare}&=K\left[S_{n-1}+U_n(H_p+D)+V_n
        +2(d-2)\{S_n(H_{p+1}+D)+W_n\}\right].
\end{aligned}
$$

The first line uses $S=C^2-y^2$ in ⟨1⟩1. [cutoff.py](cutoff.py) obtains
$C$ and $S$ by division of the Taylor series of $\cosh y$ and
$\sinh y/y$, and $L_j=C_j/(2j)$ for $j>0$. All divisors of series have
constant one, so each new coefficient is fixed by lower ones.

**⟨2⟩4.** At fixed $eF$, $m^2\partial_{m^2}(m^4 z^n)=(2-d)m^4 z^n$.
By (4.23)–(4.25) the bare result contains the mass shift
$\delta m^2/m^2=(3a/2)(D+5/6)$. Subtract

$$
B_n^{\rm mass}=\frac32(2-d)A_n^{\rm cut}(D+5/6).
$$

Since $D_yS=2(S-U)$, we have $U_n=(1-d/2)S_n$. The $D$ coefficient
in either term is $\frac32(d-2)KS_n$. This proves cancellation for every
$n$. A change $5/6\mapsto5/6+\Delta$ leaves that test intact and moves
the answer by $3(n-1)A_n\Delta$. See `cutoff_log_cancels` and
`mass_scheme_shift` in [Series.lean](Series.lean).

**⟨2⟩5.** To identify the finite answer analytically, $D_y L=C-1$ gives
$V_n=(1-d/2)W_n-d S_n/4$ by differentiating $W$. Therefore

$$
B_n^{\rm bare}-B_n^{\rm mass}
 =KS_{n-1}+\frac32 K(d-2)\left[W_n+(H_{d-2}-1)S_n\right].
$$

**⟨3⟩1.** From ⟨1⟩1, $S=(1-D_y)C$. Also
$CL=L+D_y(L^2)/2$, so
$W=(1-D_y)(CL)+C(C-1)$.
Using $C^2=S+y^2$ and $d\ge4$ gives

$$
W_n+(H_{d-2}-1)S_n=(1-d)\left[\frac d2(L^2)_n+H_d C_n\right].
$$

**⟨3⟩2.** Put $R=(d-1)!/4^n$. Then $R C_n=q_n$,
$L_j=4^j q_j/(2j)!$ for $j>0$, and so
$d R(L^2)_n=\sum_{j=1}^{n-1}\binom{d}{2j}q_j q_{n-j}$.
By Miki's identity, adding $2H_d q_n$ changes the binomial sum into
$\sum_{j=1}^{n-1}q_j q_{n-j}$.

**⟨3⟩3.** Now $KS_{n-1}=-(d-3)q_{n-1}/32$ and
$8K(d-2)(d-1)=R$. Substitute ⟨3⟩1–2 into ⟨2⟩5 to recover ⟨1⟩2.
[Cutoff.lean](Cutoff.lean) proves `subtracted`, `harmonic` and `reconcile`
with the indicated coefficient, normalisation and Miki identities as explicit
hypotheses. **QED.**

### ⟨1⟩4. Check the independent quartic projection

**⟨2⟩1.** With metric $(+---)$, $\epsilon_{0123}=+1$ and
$\widetilde F_+=-i F_+$, $(F_+\cdot\widetilde F_+)^2=-(F_+\cdot F_+)^2$.
Use the two invariant couplings in the [programme](../../../docs/qed-programme.md)
and [Ravndal, (2)–(3)](https://arxiv.org/pdf/hep-ph/9708449#page=3).
Converting $\alpha^2/90$ to $e^4/\pi^2$ units gives $1/1440$.

**⟨2⟩2.** Thus $A_2=(1-7/4)/1440=-1/1920$ and
$B_2=(40/9-(7/4)(1315/252))/1440=-5/1536$. Independently
$q_1=1/12$, $q_2=-1/120$ give the same numbers by ⟨1⟩1–2.
In ⟨1⟩3 the bare constant is $-1/512$ and the subtraction is $1/768$.
See `projected_four_photon` and the finite-shift test in [replay.py](replay.py).
This projection checks one linear combination of the two invariant couplings.
**QED.**

### ⟨1⟩5. Extract an outgoing labelled vertex

**⟨2⟩1. Fix the helicity.** Use
$p_{\alpha\dot\alpha}=p^0{\bf1}+\vec p\cdot\vec\sigma$, so
$\det p=p^2$ and $2p\cdot q=\det(p+q)-\det p-\det q$.
Write $k_i=\lambda_i\tilde\lambda_i^T$,
$\epsilon_i^+=\sqrt2\,r_i\tilde\lambda_i^T/\langle r_i i\rangle$,
with nonzero reference denominator. Angle and square brackets are
determinants of undotted and dotted columns, respectively. All contractions
are bilinear. These conventions give
$\widetilde T_i=-iT_i$ for $T_i=k_i\wedge\epsilon_i^+$ as in
[Martin, Schubert and Villanueva Sandoval, (2.3)–(2.12)](https://arxiv.org/pdf/hep-th/0301022#page=4).

**⟨3⟩1.** Contract two wedges. Using the rank-one matrices of ⟨2⟩1 gives

$$
\begin{aligned}
T_i\cdot T_j
 &=2\{(k_i\cdot k_j)(\epsilon_i\cdot\epsilon_j)
         -(k_i\cdot\epsilon_j)(\epsilon_i\cdot k_j)\}\\
 &=[ij]^2\,
 \frac{\langle ij\rangle\langle r_i r_j\rangle
       -\langle i r_j\rangle\langle r_i j\rangle}
      {\langle r_i i\rangle\langle r_j j\rangle}
 =[ij]^2 .
\end{aligned}
$$

The last step is the two-dimensional determinant identity. In particular
$T_i\cdot T_i=0$. Reversing the bracket changes its sign twice.
Changing the reference shifts $\epsilon_i$ by a multiple of $k_i$,
which drops out of the wedge. Replacing $\epsilon_i$ by $k_i$ kills
the wedge. [Pairing.lean](Pairing.lean) proves `reference_independent`,
`weight_sym` and `pure_gauge`.

**⟨2⟩2. Count the labels.** Introduce commuting markers $s_i$ and put
$T=\sum_i s_iT_i$. By ⟨2⟩1,
$T\cdot T=2\sum_{i<j}s_i s_j[ij]^2$. The coefficient of
$s_1\cdots s_{2n}$ in $(T\cdot T)^n$ selects each label once. Each
matching can be ordered in $n!$ ways and its pairs oriented in $2^n$
ways. Thus the coefficient is $2^n n!\,\mathcal H$, with
$\mathcal H=\sum_P\prod_{\{i,j\}\in P}[ij]^2$. There is no further
division by $(2n)!$. In the notation $f^2=T\cdot T/4$ this becomes
$\chi_{2n}=n!\mathcal H/2^n$.

**⟨3⟩1.** To see completeness directly, fill the slots by repeatedly
deleting a position from the remaining list. Deleting two positions in
either order preserves the same residual list. Move the pair containing
the first label to the front. That pair had $n$ choices of location and
two orientations. Recursion now visits each unordered matching once by
choosing the partner of the first remaining position. The empty list has
weight one. Equal momenta can occupy distinct positions.

**⟨3⟩2.** This proves the factor by induction and counts $(2n-1)!!$
matchings. With a zero wedge, either the chosen pair contains its label
and vanishes or that label survives in the residual list. Induction proves
the external Ward identity at every position. See `pick_swap`, `anchor_slots`,
`labelled_factor`, `matching_count` and `ward` in [Pairing.lean](Pairing.lean).

**⟨2⟩3. Restore the phases.** For the waves in the claim,
$F_i=iT_i$ after stripping the exponential. The action supplies
$m^4(e^2/m^4)^n$, the derivatives give $i^{2n}=(-1)^n$, and the
spacetime integral supplies $(2\pi)^4\delta^4(\sum k_i)$. The expansion
of $\exp(iS_{\rm int})$ contributes the remaining vertex $i$.
Applying ⟨2⟩2 gives the boxed amplitude. The spinor determinant and
the two-loop exchange already include the closed-loop sign, traced spin
states and both traversal directions. Charge conjugation gives
$(-1)^{2n}=+1$ under reversal at one loop and $(-1)^{2n+2}=+1$ at two
loops. Odd numbers of external photons cancel. Doubling a constant-field
coefficient for a second fermion orientation would count it twice.

**⟨2⟩4. Translate the literature.** With the algebraic insertion
$\mathcal L(T)$ the result lacks $(-1)^n$. This is the signed kernel of
[Dunne and Schubert, (5.17)–(5.21)](https://arxiv.org/pdf/hep-th/0205004#page=18).
[Martin et al., (1.3), (4.4) and the appendix](https://arxiv.org/pdf/hep-th/0301022#page=2)
use $\mathcal L(iT)$. With their common factor
$-m^4(2e/m^2)^{2n}\chi_{2n}/(8\pi^2)$ and an extra $\alpha\pi$ at two loops,

$$
c_{\rm spin}^{(1)}(n,0)=-8(-1)^n A_n,\qquad
\pi^2c_{\rm spin}^{(2,\rm irr)}(n,0)=-8(-1)^n B_n .
$$

At $n=3$ this gives $+7/960$ for the second combination.
[Edwards, Huet and Schubert, (20)](https://arxiv.org/pdf/1807.10697#page=6)
as printed gives $-7/960$ after multiplication by $\pi^2$.
The Fourier factor converts it to the positive entry in their
[Table 1](https://arxiv.org/pdf/1807.10697#page=10).
At four photons both conventions coincide. **QED.**

### ⟨1⟩6. Evaluate the matching sum without listing matchings

**⟨2⟩1.** For a dotted spinor $s=(u,v)$ form
$P_s=u^2X+uvY+v^2Z$. Define a linear functional $E$ on monomials by

$$
E[X^iY^{2j}Z^i]=i!(-1)^j\frac{(2j)!}{j!},\qquad
E[X^iY^bZ^k]=0\quad\text{if }i\ne k\text{ or }b\text{ is odd}.
$$

**⟨2⟩2.** On monomials this gives
$E[P_s Q]=E[(v^2\partial_X-2uv\partial_Y+u^2\partial_Z)Q]$.
Acting on $P_t$ the differential operator returns $\det(s,t)^2$.
The product rule therefore pairs the first spinor with every remaining
one and recursively removes the pair. Since $E[1]=1$, this is exactly
$\mathcal H$ of ⟨1⟩5. This algebraic argument needs no probability measure.
The Lean steps are `moment_rule`, `lower_comm`, `wick` and `compact_correct`.

**⟨2⟩3.** Multiply the linear forms successively, retaining coefficients
indexed by the powers of $X,Y$. Total degree fixes the power of $Z$.
Each old coefficient contributes to three cells, where equal exponents
can be merged by addition. At degree $j$ there are at most
$\binom{j+2}{2}$ cells. Two consecutive layers suffice.
`pairing_sum` in [helicity.py](helicity.py) thus uses $O(N^3)$ arithmetic operations
and $O(N^2)$ stored numbers. For $N=100$ the last layer has at most
5,151 cells for a sum over $99!!$ matchings. The formal forward fold is
proved by `advance_cell`, `merge_cell`, `advance_fold` and `phased_vertex`.
The last theorem includes the Fourier factor.

**⟨2⟩4. Reduce to one polynomial.** In $P_s$ substitute
$X=tr,\ Y=t+r,\ Z=1$. The product over legs factors as $f(t)f(r)$
for $f(t)=\prod_i(u_i t+v_i)=\sum_{k=0}^{2n} b_k t^k$. Then

$$
\boxed{\mathcal H=\frac1{n!}\sum_{k=0}^{2n}
 (-1)^{n+k} k!(2n-k)!\,b_k b_{2n-k}.}
$$

**⟨3⟩1.** Let $J(t^a r^b)$ be zero off $a+b=2n$, and otherwise
$(-1)^{n+a}a!b!$. We show $J$ on substituted monomials of original
degree $2n$ is $n!E$. On $(tr)^i(t+r)^j$ coming from $X^iY^jZ^k$,
total degree in $t,r$ forces $2i+j=2n$, hence $k=i$ and $j=2l$.

**⟨3⟩2.** Set $P_0(a,b)=a!b!$ and
$P_{j+1}(a,b)=P_j(a+1,b)-P_j(a,b+1)$.
Expanding one $t+r$ at a time gives
$J((tr)^i(t+r)^{2l})=(-1)^l P_{2l}(i,i)$.
Adding the two shifts of $P_j$ gives $(a+b+j+2)P_j$ by induction
from $P_0$. Using this sum when differencing the previous step yields

$$
P_{j+2}=(a-b)P_{j+1}+(j+1)(a+b+j+2)P_j .
$$

At $a=b=i$ the first term vanishes. Iteration gives
$P_{2l}(i,i)=(i+l)!\,i!\,(2l)!/l!$. Since $n=i+l$, this proves the
required moment identity. Apply $J$ to $f(t)f(r)$ to obtain the box.
The Lean proofs run from `Binary.mixed_sign` through `Binary.diagonal_moment`
to `Binary.binary_haf` in [Pairing.lean](Pairing.lean).

**⟨3⟩3.** In `binary_sum` update $b_k\leftarrow v b_k+u b_{k-1}$
from high to low, so both old inputs are available. Adjacent weights
in the boxed sum have ratio $-(k+1)/(2n-k)$. Each weight is integral
because at least one of $k,2n-k$ is $\ge n$. Thus `labelled` uses
$O(N^2)$ arithmetic and $O(N)$ numbers, just 101 polynomial entries
at $N=100$. The cubic calculation in ⟨2⟩3 remains an independent check.
**QED.**

### ⟨1⟩7. Check the boundary of the answer

**⟨2⟩1. A four-leg example.** Use complex null momenta given by the
following integer spinor columns.

| leg | $\lambda_i$ | $\tilde\lambda_i$ |
|---:|:---:|:---:|
| 1 | $(-1,-1)$ | $(1,0)$ |
| 2 | $(-1,1)$ | $(0,1)$ |
| 3 | $(1,0)$ | $(1,1)$ |
| 4 | $(0,1)$ | $(1,-1)$ |

The four outer products sum to zero. A common rescaling of the momenta
takes them into the low-energy regime. The three pairing products are
$4,1,1$. Thus $\mathcal H=6$, the 24 ordered terms sum to $48$, and

$$
\mathcal M_{\rm loc}=\frac{e^4}{\pi^2m^4}
\left(-\frac1{40}-\frac5{32}a\right)
$$

at the displayed scale. [replay.py](replay.py) expands the 24 and 720
slot assignments for four and six momentum-conserving legs from
polarised matrix determinants. It changes all reference spinors and tries
each Ward replacement. The six-leg case tests the otherwise invisible
Fourier sign. It also checks the moment algorithm against direct pairing
through ten legs, and at 100 legs with 50 copies each of $(1,0),(0,1)$
where only the $50!$ cross-matchings survive. A second hundred-leg test
uses $\tilde\lambda_i=(1,i)$ for $1\le i\le100$, compares the two
polynomial calculations and checks an $\mathrm{SL}(2)$ shear and the
quadratic scaling in one leg.

**⟨2⟩2. Exclude a different sector.** At two loops a photon can connect
two one-loop vertices. Cutting the photon disconnects the graph and
the contribution scales as $N_f^2$ for $N_f$ equal species. The first
on-shell interaction on each loop is quartic, hence this sector starts at
$4+4-2=6$ external legs. In the constant-field limit the photon pole
matters even for currents vanishing at zero momentum. See
[Gies and Karbstein, (32)](https://arxiv.org/pdf/1612.07251#page=14).

**⟨3⟩1. A source correction.** [Edwards et al., (1) and Table 1](https://arxiv.org/pdf/1807.10697)
give $7/960$ irreducible and $1/7200$ reducible for six plus legs in
the units of ⟨1⟩5. The later [note added by Gies and Karbstein](https://arxiv.org/pdf/1612.07251#page=28)
restores a missing $1/2$ in the constant-field formula,

$$
\mathcal L^{(2)}_{\rm 1PR}=\tfrac12
 \frac{\partial\mathcal L^{(1)}}{\partial F^{\mu\nu}}
 \frac{\partial\mathcal L^{(1)}}{\partial F_{\mu\nu}} .
$$

At $F_-=0$ the derivative of a term containing $F_-^2$ vanishes.
The quartic plus interaction gives $4 e^2 A_2 z F_+/\pi^2$.
Squaring with the corrected prefactor gives
$B_3^{\rm red}=32 A_2^2=1/115200$, or $1/14400$ in table units.
Both the printed sum and the corrected constant-field sum fail the 1PI
check. A full connected prediction at generic momenta requires the
appropriate sewing and infrared prescription.

**⟨2⟩3. Scope of the evidence.** The Lean files import only `Std`.
Their theorems check finite algebra over rational numbers. The determinant
and matching identities extend polynomially to complex spinors with
nonzero reference denominators. The analytic input integrals, regulator
limits, physical matching and Miki's identity remain outside Lean.
The direct comparison of three executables is finite evidence through
$n=50$. Python, its CSV formatting and the Lean runtime are outside the
theorem statements. This control does not calculate the general-background
counterterms, prove internal gauge-parameter cancellation, or evaluate
three-loop coefficients. **QED.**
