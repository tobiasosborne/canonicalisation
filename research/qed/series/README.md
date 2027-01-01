# A generating system for the one-circuit Euler–Heisenberg integrand

**Result.** Each of the two bare three-loop kernels has one field-dependent
denominator $U(b)^4$. Its numerator and $U$ are finite sums of powers of
$b$ times exponentials of linear forms in the four massive proper times.
Negative powers cancel locally at zero. Consequently one triangular
convolution, with a nonzero constant pivot, gives *every* multiplicity at
fixed times. At order $b^{2n}$ only powers of the zero-field graph polynomial
survive in denominators. The trace retains every power of $d-4$.

**After integration**, sections 4–6 reduce the bare coefficient at every
order to three meromorphic functions with rational coefficients in the
regulator. Section 7 checks on-shell matching under explicit inputs and
explains the obstruction to a linear recurrence at one and two loops.
Section 8 gives the cost and a lower bound for this implementation.
[The adjacent threshold proof](adjacent.md) further gives **one
integrated component at all orders**. The finite bare $\zeta(3)$
multiplier of the two adjacent pairings, including loop weights,
is $z^2/(2(1-z))$. Its hundred-photon coefficient is $1/2$.
The full $N=100$ kernel is computed at a parameter point only.

Run `bash research/qed/series/check.sh` from the repository root or pass its
absolute path from anywhere. It uses Python 3 standard library and the
repository's pinned Lean through elan, without building the library.
`python3 kernel.py` in this directory prints point values.
`basis("X", (1,2,3,4,5,6), 50)` returns rational arrays indexed by
(number of distinct spectator labels, number of Wick pairs), then by
$n=0,\ldots,50$. `evaluate(rows, d-4)` sums those arrays with falling
factorials. The API accepts exact rational positive times.

## 1. Sewing the loop

**Assumptions.** Euclidean Feynman gauge, $\{\gamma_\mu,\gamma_\nu\}=2\delta_{\mu\nu}$,
$\operatorname{tr}1=4$, one massive Dirac loop, no reducible propagation.
Use dimensional continuation with four physical axes and
$\delta=d-4=-2\epsilon$ spectators. The constant field has
$J_{12}=J_{34}=1$, $J^T=-J$, $J^2=-1$ on physical axes, zero elsewhere.
Set $b=ef/m^2$, $z=4b^2$, $a=\alpha/\pi$ and work in mass units. Assume
the proper-time resolvent, free photon heat kernel, Gaussian Wick rule
and dimensional regularisation of the resulting integrals. These are
analytic physics inputs. All coefficient manipulations at positive times
are local at $b=0$.

**Claim.** With $r=2$ photon chords ($r=1$ also works), $l=2r$ ordered
electron segments, $L=r+1$, the bare contribution divided by the common
factor $-m^4a^rR^L/(8\pi^2)$, $R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon)$,
is

$$
 \frac{(-1)^r}{4r\,4^r\,\Gamma(1+\epsilon)^L}
 \int_{\mathbb R_+^{3r}}\!d^ls\,d^ru\,
 e^{-\sum_i s_i}\sum_P U_{P,0}^{-\delta/2}\,K_P(b,\delta).
$$

The dimensionally continued Lagrangian here carries the overall
$\mu^{2\epsilon}$ converting the density to mass dimension four.
$P$ runs over pairings of ordered vertices. After time integration take
$2A+X$ for $A=(01)(23)$ and $X=(02)(13)$. Before integration the other
adjacent pairing requires a cyclic relabelling of times. Each displayed
$K$ contains the **full trace**. Thus at three loops the factor per raw
pairing is $1/128$ and at four photons it is $1/2048$ on the $b^4$
coefficient. The corresponding two-loop factor before converting fields
is $-1/16$.

⟨1⟩1. Expand the log determinant in the quantum photon. Order $2r$
gives $- (ie)^{2r}/(2r)$ times the cyclic product. Wick pairings of the
photon field give the indicated chords. Removing one vertex integral for
the volume leaves $3r-(2r-1)=L$ factors $(4\pi)^{-d/2}$ after Gaussian
integration. At $\epsilon=0$ use $e^2=4\pi^2a$. Division by the common
factor gives the prefactor claimed above. This agrees at $r=1$ with
[Dunne and Schubert I, (4.10)](https://arxiv.org/pdf/hep-th/0205004#page=13).

⟨1⟩2. Write $S_i=\sinh(bs_i)/b$, $C_i=\cosh(bs_i)$, $H_i=C_i/S_i$,
$T=iJ$, $E_i=\exp[ibs_i(\gamma_1\gamma_2+\gamma_3\gamma_4)]$.
Each oriented segment from $x=x_i$ to $y=x_{i+1}$ contributes
$\gamma_{\mu_i}(1+\gamma\cdot w_i)E_i$, with
$w_i=(H_i+bT)(x-y)/2$ on the physical axes and $(x-y)/(2s_i)$ on
spectators. Its scalar multiplier is

$$
 (4\pi s_i)^{-d/2}(s_i/S_i)^2 e^{-s_i}
 \exp\left[\tfrac b2 x^TTy
 -\tfrac14 H_i|x-y|_4^2-\tfrac1{4s_i}|x-y|_\delta^2\right].
$$

* ⟨2⟩1. In gauge $D_x=\partial_x-bTx/2$, differentiating the phase
  replaces $x$ by $x-y$ in the connection. The radial heat equation
  gives $\partial_s H=b^2-H^2$, $\partial_s\log S=H$, with
  $sH\to1$, $S/s\to1$. This verifies the scalar Gaussian and its
  delta-function normalisation. Compare the four-dimensional scalar
  propagator in [I, (4.14)](https://arxiv.org/pdf/hep-th/0205004#page=13).
* ⟨2⟩2. Squaring $\gamma D$ adds $ib(\gamma_1\gamma_2+\gamma_3\gamma_4)$.
  Applying $(1-\gamma D_x)$ to the squared heat kernel gives precisely
  the stated $w_i$. Dropping the phase would also change this derivative.

⟨1⟩3. Delete vertex $l-1$ and let $D_i=e_i-e_{i+1}$ be columns with
that row deleted, indices cyclic. Write $P_j$ for analogous chord
columns, $A_{xy}$ for the number of oriented circle edges $x\to y$
minus the reverse count, with root row and column removed. For $q=\pm1$ set

$$
 M_q=\sum_i H_i D_iD_i^T+\sum_j u_j^{-1}P_jP_j^T-qbA,\quad
 B=\prod_i S_i\prod_j u_j,\quad U=B\det M_+,\qquad U_0=U(0).
$$

The sum of phases of ⟨1⟩2 gives the last term of $M_q$ since $T^T=-T$.
It is translation invariant around the loop. Each eigenspace of $T$
has dimension two and $M_- = M_+^T$. The physical Gaussian and scalar
prefactors give $U^{-2}$, spectators $U_0^{-\delta/2}$. Positive times
give a positive definite rooted zero-field quadratic form. In particular
$U_0>0$. `Series.phase_square` in [Kernel.lean](Kernel.lean) checks the
phase correction $b^2(M_{00}+2M_{02}+M_{22})$ for four vertices,
where $M$ in this expression is the symmetric part.

⟨1⟩4. Use Wick's rule on subsets of the $w_i$. Each pair $i<j$ gives
a physical tensor $\sum_{q=\pm1}(1+qT)/2$ with its **individual**
summands multiplied by

$$
 \frac{W_{ij,q}}{2U}\exp(qb(s_i-s_j)),\qquad
 W_{ij,q}=\frac B{S_iS_j}D_i^T\operatorname{adj}(M_q)D_j .
$$

Indeed the coordinate covariance is $2M_q^{-1}$ and the two derivative
factors give $(H_i+qb)(H_j-qb)/4$. Use $C_i+qbS_i=e^{qbs_i}$.
A spectator pair contributes $W_{ij,0}/(2U_0)$ times its identity,
with the zero subscript denoting evaluation at $b=0$. Photon pairs give
the identity across all axes. Let $K$ be $U^{-2}$ times this Wick sum
inside the ordered trace from ⟨1⟩2. This supplies every factor in the
claim by ⟨1⟩1–3. QED.

## 2. Finite trace and recurrence

**Claim.** For $r=1,2$, the kernel in §1 is a polynomial in $\delta$
of degree at most $2r$. Write $\delta^{\underline h}$ for a falling
factorial. There are regular Laurent exponential polynomials $P_{h,k}$ with

$$
 K=\sum_{h,k}\delta^{\underline h}
 \frac{P_{h,k}}{2^r U_0^r U^{2+r}},\qquad 0\le k\le r .
$$

Here $k$ counts Wick pairs among the slashed numerators.

⟨1⟩1. Choose one partial matching of the $l$ numerators. There are
$1+6+3=10$ for $l=4$. Each chord and each Wick pair chooses one of two
physical planes or a spectator axis. Distinct axes from different
planes, and distinct spectators, anticommute. Sorting the endpoints
by colour contributes one minus sign per crossing of differently
coloured arcs. Nested arcs have even parity. Naming new spectator
colours in first-occurrence order leaves $\delta^{\underline h}$
actual choices, since each new label excludes its predecessors. At most
$r+k$ labels occur. Polynomial continuation supplies the general $\delta$.

⟨1⟩2. On one plane choose Pauli $X,Y$, so $iXY=-Z$. A physical pair
with projector $(1+qT)/2$ inserts
$(X-iqY)\otimes(X+iqY)/2$. For $q=+1$ these are twice a lowering and
a raising matrix after taking out the common factor 2, and for $q=-1$
the roles reverse. Sweep the word from right to left starting with each
of four spin states. Read the plane eigenvalue $q$ of $-Z$ at the
right endpoint, flip it and require $-q$ at the left endpoint before
flipping back. Invalid transitions are zero. Each physical pair weighs
2. At segment $i$, record the sum of the two eigenvalues before its
optional slash, then add the exponential shifts of §1 ⟨1⟩4. The trace is
the sum over closed paths. Each spectator label occurs an even number
of times and squares to 1 after sorting, so no additional spin dimension
factor occurs. This derives `spin_routes`.

⟨1⟩3. The determinant is affine in each rank-one edge weight.
Inserting $tD_jD_i^T$ gives the marked adjugate as its linear
coefficient. Any term picking that source and either endpoint edge
has a repeated column or row direction. Thus the marked determinant
is independent of both endpoint weights. See `Series.det_affine` and
`Series.endpoints_absent` for general three-dimensional matrices and
vectors. For a one-dimensional root matrix the adjugate is 1.
Consequently multiplying by $B$, or $B/(S_iS_j)$ for the marked
coefficient, cancels all denominators, including photon times.
`minors` computes the integer coefficients by the Leibniz formula.

⟨1⟩4. In a path with $p$ physical Wick pairs and $k-p$ spectator
pairs, multiply the signed spin exponential and all $W$'s by
$2^{r-k}U^{r-p}U_0^{r-k+p}$. Putting this over the displayed common
denominator restores precisely §1 ⟨1⟩4. Each $S,C$ is a sum of two
exponential monomials with at worst a factor $b^{-1}$. Thus `build`
needs only finite products. It uses $2^lU,2^lW$ to avoid halves, so
`basis` restores the factor $2^{2l-r}=2^{3r}$. Simultaneous reversal
of spin states and $q$ gives even series. QED.

**Computing coefficients.** For each row after scaling, let $p_n,q_n$
be the $b^{2n}$ coefficients of numerator and denominator.

⟨1⟩1. A term $c b^j e^{wb}$ contributes $c w^t/t!$ at $j+t$, $t\ge0$.
Include all negative degrees and check their cancellation. Equivalently
clear the largest negative power $b^{-J}$. Every resulting term of
degree $k=j+J$ is killed by $(\partial_b-w)^{k+1}$, by the product rule.
Thus there is a constant-coefficient differential system for the **cleared**
data even for incommensurable segment times.

⟨1⟩2. Initialise $y_0=p_0/q_0$ and use
$y_n=(p_n-\sum_{i<n}y_i q_{n-i})/q_0$. Multiplying through gives the
Cauchy product at $n$. Earlier equations are unchanged by appending
one coefficient. Conversely, by induction each next coefficient is
forced since $q_0\ne0$. `Series.divide_length`, `divide_correct`,
`product_unique` and `replay_exact` prove termination by structural
recursion, correctness, uniqueness and equality of accepted lists to
the computed answer. Missing terms and zero pivots are rejected. The
positive and mutated examples reduce in the Lean kernel. QED.

⟨1⟩3. Expanding $U^{-2-p}$ around $U_0$ requires at most $n$ positive
increments since $U-U_0=O(b^2)$. Including $k-p$ spectator denominators
and restoring $U_0^{-\delta/2}$ gives denominators of the form
$U_0^{d/2+k+j}$ with $0\le j\le n$. Every numerator is polynomial in
the six times by ⟨1⟩3 of the trace proof and the exponential formula.
Under a common dilation of all times by $\lambda$, $U$ becomes
$\lambda^L U(\lambda b)$, and each Wick covariance gains $\lambda^{-1}$
at the shifted argument. Hence at order $2n$ with rank $k$ the integrand
without the mass exponential has degree $2n-Ld/2-k$. Fixing
$\sum s_i=1$ integrates the overall scale with
$\Gamma(3r+2n-Ld/2-k)$. This leaves the boundary singularities of the
projective integral to be treated separately. QED.

## 3. Evidence and limits

[cartesian.py](cartesian.py) builds a **dense** two-coordinate Gaussian
with vertex 0 deleted, separately using a one-coordinate Gaussian for
spectators. Rotating the second coordinate of each physical plane by
$i$ changes its metric and Clifford square to $-1$, keeping the entire
check rational. The determinant for the whole two-plane is squared
relative to one eigenvalue block, so both planes together require its
reciprocal exactly once, with the metric sign removed. The oracle
multiplies signed Clifford blades, commuting each spin exponential to
the left. It enumerates actual Cartesian labels. It shares no producer
code and uses neither a marked determinant nor the spin-state walk.

At $(s_0,s_1,s_2,s_3,u,v)=(1,2,3,4,5,6)$ the two calculations agree
through $b^4$ at every integer $d=4,\ldots,8$, with the spectator
determinant and mass exponential stripped. These five samples determine
the polynomial by §2. Selected raw trace results at $d=4$ are

| Sector | $U_0$ | $[b^4]K$ | $[b^4]K$ at all times 1 |
|---|---:|---:|---:|
| A | 477 | $-5426369615296/80789096315205$ | $-18233/43740$ |
| X | 601 | $-3258183240166208/706867624881054015$ | $-5141/9216$ |

[test_kernel.py](test_kernel.py) also checks the two-vertex case,
homogeneity, unit-time values, a deleted phase, malformed inputs and
regression digests for every rational row through $b^{100}$ at the
asymmetric point. Only the low orders have the independent Cartesian
check. For A and X the trace producer has respectively 141 and 137
nonzero (spectator count, charged Wick matching) groups, independent
of photon multiplicity. These are computational checks. There is no
Lean correspondence theorem for the Python implementation, analytic
continuation, Gaussian measure or full Clifford trace. A failed or
interrupted run certifies nothing.

There is precedent for generating unrenormalised spinor kernels in
[Schubert, section 9](https://arxiv.org/pdf/hep-th/0101036#page=150).
[Huet, Rausch de Traubenberg and Schubert](https://arxiv.org/abs/1812.08380)
give two three-loop representations in **1+1** dimensions. The result
here concerns the stated $4+(d-4)$ split. No priority claim is intended.

## 4. Blind predictions from dimension-shifted scalar integrals

The first evaluation, before comparison to counterterm predictions, gives
the following coefficients after integrating and dividing by the common
factor in §1. The rows already include the conversion to $z$ and the
weights $(2A+X)/128$. They **still need on-shell mass counterterms**.

| $n$ | double pole | simple pole | finite rational | finite multiplier of $\zeta(3)$ |
|---|---:|---:|---:|---:|
| 2 | $3/160$ | $7/256$ | $-24203/221184$ | $2703/81920$ |
| 3 | $-1/56$ | $-727/13440$ | $-1513777/103219200$ | $-75143/2752512$ |
| 4 | $9/320$ | $9677/89600$ | $5621299481/45298483200$ | $5457191/134217728$ |
| 5 | $-3/44$ | $-44003/147840$ | $-60383042548259/125567395430400$ | $-562055715/5905580032$ |
| 6 | $691/2912$ | $30301891/26906880$ | $430960425447689651/198625916564275200$ | $4322182941539/13400297963520$ |

Reproduce with `python3 -B predictions.py 2 3 4 5 6` from this directory.
The initial rows were recorded in commits `1526d2b` (two and three),
`abcd6c2` (four), `6b9824f` (five) and `ae4dca2` (six). The two individual sector
rows in [predictions.py](predictions.py) are raw integrated $b^{2n}$
coefficients with only $\Gamma(1+\epsilon)^{-3}$ applied.

## 5. Integrating a whole coefficient without a new master family

**Claim.** With the hypotheses below, at *any* $n$ each raw three-loop
coefficient, divided by $\Gamma(1+\epsilon)^3$, is in

$$
 \mathbb Q(\epsilon) + \mathbb Q(\epsilon)\,G(\epsilon)
                     + \mathbb Q(\epsilon)\,\mathcal B(\epsilon).
$$

$G$ is a gamma quotient and $\mathcal B$ is the equal-mass four-line
vacuum integral in $2-2\epsilon$ dimensions, normalised the same way.
This is a spanning statement, with an explicit triangular algorithm.
It does not assert independence. It applies to the single-circuit
sectors in section 1. The proof gives a three-component rational recurrence
after integration, in auxiliary integer indices. It does not imply a
fixed-length recurrence in $n$.

**Additional hypotheses.** Use meromorphic continuation of Euclidean
massive vacuum integrals with massless edges, invariance under unit
Jacobian momentum reroutings, and the zero integral of an IBP total
derivative in dimensional regularisation. Set scaleless integrals to
zero. These assumptions allow additional analytic regulators followed
by continuation when separate terms have incompatible convergence strips.
The coefficient integral is the dimensionally regulated termwise
weak-field expansion. No interchange of an infinite series with an
unregulated integral is required.

⟨1⟩1. **Shift the dimension.** For a route with $k$ Wick pairs and
$p$ physical pairs expand the physical denominator by

$$
 U^{-2-p}=\sum_{j=0}^n (-1)^j {1+p+j\choose j}
 (U-U_0)^j U_0^{-2-p-j} + O(b^{2n+2}).
$$

By section 2 this gives a polynomial times $U_0^{-h}$, with
$h=2+k+j-\epsilon$. Integrate each scalar loop using
$d^{2h}p/\pi^h$. For a monomial of exponents $m_i$, the Gaussian
Schwinger formula gives the scalar integral with propagator powers
$m_i+1$, multiplied by $\prod_i m_i!$. One can check the determinant
directly by setting $b=0$ in section 1 and completing momentum squares with the
routings below. [moments.py](moments.py) uses the integer substitution
$b\mapsto D b$, $D=\prod_{p\text{ prime}\le 2n+1} p$ and an extra $2^r$ to clear Taylor and Wick
denominators. For $j>0$, the valuation of $(j+1)!$ at each prime
is at most $j$ by the digit sum formula. Thus the scaled coefficients
of $C$, $S$ and the exponentials are integers. The code undoes this
scaling on extraction. Packed exponents
are guarded by the total degree bound and a failed bound is an error.

⟨1⟩2. **Open an alternating circuit.** Write $D(x)=x^2+1$.
Define $X(a,b,c,d,e,f)$ by denominators

$$
  D(x),\ D(x-z),\ D(y-z),\ D(y),\ (x-y)^2,\ z^2
$$

in this order, raised to the indicated powers. Here $z$ is a dummy
momentum local to this proof. Denote an index shift by $b^+$ or $f^-$.
The IBP derivative $\partial_z\cdot z$ gives

$$
 (2h-2f-b-c)X =
 b\,b^+(f^- - a^-)X + c\,c^+(f^- - d^-)X .
$$

Indeed $2z\cdot(z-x)=z^2+D(x-z)-D(x)$ and similarly for $y$.
The sum $a+d+f$ decreases. Reflections exchange the ends of the
massless line, and an interchange of the two photons allows the smaller
power as $f$. Choosing the smaller of $a+d,b+c$ next can only improve
the descent after a step. At $f=0$ one has two massive bubbles sharing
the momentum $x-y$. At $a=0$ use the three massive momenta
$x-z,y-z,y$ for an adjacent graph, with $y-z$ central. At $d=0$ reflect.
This exhausts the generated boundary.

⟨1⟩3. **Reduce adjacent graphs to gamma products.** Use the three massive
momenta $x,y,z$ with powers $a,b,c$ and massless differences
$x-y,z-y$ with powers $e,f$. For the original A pairing, consecutive
indices give $a,b,c,d$ around the circuit, so the central exponent here
is $b+d$. Acting with $\partial_x\cdot(x-y)$ gives

$$
 (2h-2e-a)A = a\,a^+(e^- - b^-) A.
$$

By the same scalar product identity as ⟨1⟩2, $b+e$ decreases until either
$e=0$ or $b=0$.

* ⟨2⟩1. For $e=0$ obtain the tadpole
  $T_h(a)=\Gamma(a-h)/\Gamma(a)$ and a two-mass sunset.
  The latter with powers $a,c$ and massless power $k$ is
  $$
  S_h(a,c,k)=\frac{\Gamma(h-k)\Gamma(a+c+k-2h)
  \Gamma(a+k-h)\Gamma(c+k-h)}
  {\Gamma(h)\Gamma(a)\Gamma(c)\Gamma(a+c+2k-2h)} .
  $$
  Integrate the massless time against the affine determinant
  $s t+(s+t)u$, then separate $s+t$ and $s/(s+t)$. The beta and scale
  integrals give the displayed factors. With $k=0$ this gives two
  tadpoles. For integer $k$ the gamma recurrence reduces the normalised
  result to a rational function.
* ⟨2⟩2. For $b=0$ perform the massless $y$ bubble first. Feynman
  combination of its two powers gives the factor
  $\Gamma(h-e)\Gamma(h-f)\Gamma(e+f-h)/
  (\Gamma(e)\Gamma(f)\Gamma(2h-e-f))$ multiplying
  $S_h(a,c,e+f-h)$. Substitute ⟨2⟩1 and shift every gamma argument to
  $1+\ell\epsilon$. The remaining common quotient after normalising is
  $$
  G=\frac{\Gamma(1-\epsilon)\Gamma(1+3\epsilon)
           \Gamma(1+2\epsilon)^2}
          {\Gamma(1+4\epsilon)\Gamma(1+\epsilon)^2}.
  $$

⟨1⟩4. **Reduce the shared-momentum case without extra poles at $t=-4$.**
Put $t=(x-y)^2$, $v=x'(1-x')$ for a Feynman parameter $0<x'<1$
and write $B_\lambda(t)=\Gamma(2-\lambda)\int_0^1(1+tv)^{\lambda-2}dx'$.
No normalising $\Gamma(1+\epsilon)$ is included in this notation.

* ⟨2⟩1. A bubble of powers $a\ge b>0$ in dimension $2h$ has the
  integrand of $B_{h+2-a-b}$ times
  $x'^{a-1}(1-x')^{b-1}/(\Gamma(a)\Gamma(b))$. Average over reflection
  to replace the numerator by $v^{b-1}P_{a-b}(v)/2$, where
  $P_0=2$, $P_1=1$, $P_{i+2}=P_{i+1}-vP_i$. This follows by the
  quadratic equation for $x'$ and $1-x'$.
* ⟨2⟩2. Multiply by $tv=(1+tv)-1$ under the integral. One factor of
  $v$ is removed, with $B_\lambda$ replaced by
  $((1-\lambda)B_{\lambda+1}-B_\lambda)/t$ inside any remaining moment.
  The dimensions reached never exceed $h$, because the initial power
  of $v$ is at most $(a+b-2)/2$. Repeated use on both bubbles leaves
  the two indices $\lambda,\mu\in h-\mathbb N$ and a radial exponent $e$.
* ⟨2⟩3. With measure $t^{h-e-1}dt/\Gamma(h)$ on the positive half-line
  write $I_e(\lambda,\mu)$ for the integral of $B_\lambda B_\mu$ and
  $J_e(\mu)$ for that of $B_\mu$. Integrating $t$ first, then $x'$,
  gives
  $$
  J_e(\mu)=\frac{\Gamma(h-e)\Gamma(2-\mu-h+e)\Gamma(1-h+e)^2}
                 {\Gamma(h)\Gamma(2-2h+2e)} .
  $$
  The normalised value is rational by gamma recurrence.
* ⟨2⟩4. Integrate $\partial_{x'}[(x'-1/2)(1+tv)^{\lambda-2}]$
  and the analogue with exponent $\lambda-1$. With
  $\beta_\lambda=B_\lambda(0)=\Gamma(2-\lambda)$ this yields
  $$
  t(t+4)B'_\lambda=2\beta_\lambda+((\lambda-2)t-2)B_\lambda,\qquad
  (2\lambda-1)B_{\lambda+1}=T_\lambda(1)-(t+4)B_\lambda/2 .
  $$
* ⟨2⟩5. Differentiate $t^{h-e}(t+4)B_\lambda B_\mu$ using ⟨2⟩4.
  With $A=h-e+\lambda+\mu-3$ obtain
  $$
  A I_{e-1}+4(h-e-1) I_e+
  2\beta_\lambda J_e(\mu)+2\beta_\mu J_e(\lambda)=0 .
  $$
  This lowers positive $e$. Eliminate $I_{e-1}$ by the dimension
  relation in ⟨2⟩4 to get
  $$
  2(\lambda+\mu-2) I_e =
  (A T_\lambda(1)+\beta_\lambda)J_e(\mu)+\beta_\mu J_e(\lambda)
   -A(2\lambda-1)I_e(\lambda+1,\mu).
  $$
  At $e=0$, repeatedly increase the smaller dimension until both reach
  $h$. Every pivot is a nonzero polynomial in $\epsilon$.

⟨1⟩5. **Leave only one non-elementary master.** Let
$D_h=I_0(h,h)$ where the radial dimension is also $2h$. Denote the
moments in that dimension by $I_e,J_e$ without arguments. Square the
dimension shift in ⟨1⟩4 ⟨2⟩4, remembering that the new measure gains
$t/h$. The term containing just $T_h(1)^2$ is scaleless. Thus

$$
 4h(2h-1)^2D_{h+1}=I_{-3}+8I_{-2}+16I_{-1}
       -4T_h(1)(J_{-2}+4J_{-1}).
$$

Generate the three negative moments by running ⟨1⟩4 ⟨2⟩5 backwards
from $D_h$. Starting at $h=1-\epsilon$ constructs every required
dimension from $\mathcal B=D_{1-\epsilon}/\Gamma(1+\epsilon)^3$.
Together with ⟨1⟩1–4 this proves the claim. QED.

**Second algorithm for the bubble step.** The original blind calculation
used `finish_b` in [reduce.py](reduce.py). For $D(x)^a D(x-p)^b$ at
fixed $p^2=t$, let $I$ be the bubble, $X,Y$ its two raised versions
and $U,V$ the shifts $(a-1,b+1),(a+1,b-1)$.
The two derivatives $\partial_x\cdot x$ and $\partial_x\cdot(x-p)$ give

$$
 2aX+(t+2)bY=(2a+b-2h)I+bU,\qquad
 (t+2)aX+2bY=(a+2b-2h)I+aV.
$$

⟨1⟩1. Elimination gives $at(t+4)X=t[(a+2b-2h)I+aV]+
2(b-a)I+2aV-2bU$. Each new bubble has smaller total power. An absent
line leaves a tadpole.

⟨1⟩2. For $j=1,2$ bubbles of unit powers define $M_j(e,f)$ by the
same radial measure as above with factor $(t+4)^{-f}B_h^j$.
The derivative of $t^{h-e}(t+4)^{1-f}B_h^j$ yields
$A M_j(e-1,f)+(4(h-e)-2j)M_j(e,f)+2j\beta_h M_{j-1}(e,f)=0$,
where $A=h-e+1-f+j(h-2)$. Replace the first moment by
$M_j(e,f-1)-4M_j(e,f)$ if $f>0$, otherwise lower $e$.
The $j=0$ integral is an elementary beta integral for $f>0$,
and scaleless for $f=0$. This route retains a formal $4^{-\epsilon}$
term until its exact cancellation is checked. QED.

**Proof boundary.** [Reduction.lean](Reduction.lean) proves the general
rank-decreasing reduction and uniqueness given local identities,
the triangle and bubble rank decreases, the linear elimination, the
radial and mixed shifts, the dimension square and the reflection
recurrence. Analytic premises are external. [mixed.py](mixed.py)
implements the mixed-dimension algorithm. [rational.py](rational.py)
carries exact numerator polynomials and factored denominators in
$\epsilon$. No numeric sampling or interpolation of the regulator enters.

## 6. Extracting the finite part

⟨1⟩1. From the Taylor series of $\log\Gamma(1+x)$, linear and
quadratic terms cancel in $\log G$. The cubic term is $8\zeta(3)\epsilon^3$.

⟨1⟩2. At $h=1$ the bubble integral in section 5 gives
$B_1(4\sinh^2 u)=2u/\sinh(2u)$. Hence
$\mathcal B(0)=16\int_0^\infty u^2/\sinh(2u)\,du=7\zeta(3)$
by the positive geometric expansion of the inverse hyperbolic sine.
Use analyticity of the convergent master near dimension two.

⟨1⟩3. For $P+QG+V\mathcal B$ take the finite rational part of $P+Q$
and multiply $\zeta(3)$ by $8[\epsilon^{-3}]Q+7[\epsilon^0]V$.
This step requires $Q$ to have pole order at most three and $V$ to be
regular. [predictions.py](predictions.py) checks these conditions on
the actual rational functions and stops if they fail. An all-order
master reduction need not imply those Laurent bounds term by term. QED.

## 7. Matching and the obstruction to a short linear recurrence

**On-shell map.** Write $C_L$ for a bare coefficient of $z^n$ after
dividing by the common loop factor, and $p_L=4-4n-2L\epsilon$.
Assume the Ward identity fixing $eF$, charge renormalisation contributions
outside the one-circuit sector or confined to the subtracted local terms,
and the single-circuit on-shell mass relation
$m_0/m=1+aRz_1+(aR)^2z_2+\cdots$. Use the Abelian, no-extra-fermion
terms in [Melnikov and van Ritbergen, (39)–(40) and the following
$d_1^{(2)}$](https://arxiv.org/pdf/hep-ph/0005131#page=11),

$$
 z_1=-\frac{3}{4\epsilon}-\frac1{1-2\epsilon},\qquad
 z_2=\frac{9}{32\epsilon^2}+\frac{45}{64\epsilon}+\frac{199}{128}
 -\frac34\zeta(3)+\frac{\pi^2}2\log2-\frac{5\pi^2}{16}+O(\epsilon).
$$

⟨1⟩1. A fixed-$eF$ term has mass dependence $m^{p_L}$, including
the mass power in $R^L$. Expand $(m_0/m)^{p_L}$ binomially, with the
$R$ in the mass relation evaluated at the pole mass. The order $a^2$
coefficient in units $-m^4a^2/(8\pi^2)$ is the finite part of

$$
 C_3+p_2 z_1 C_2+[p_1 z_2+\tfrac12 p_1(p_1-1)z_1^2]C_1 .
$$

⟨1⟩2. [shell.py](shell.py) computes $C_1=(1-2n)[x^{2n}]h(x)
\,\Gamma(2n-2+\epsilon)/(4^n\Gamma(1+\epsilon))$ using
$h=x\coth x$. Indeed $xh'=h+x^2-h^2$, so the square in the one-loop
spinor trace has this coefficient for $n\ge2$.
The initial value $h_0=1$ gives
$(2n+1)h_n=[n=1]-\sum_{j=1}^{n-1}h_j h_{n-j}$,
where $h_n=[x^{2n}]h$. The convolution therefore fixes every term.
The two-loop integral is computed afresh by sections 1–5 including
the regulator. The code checks the finite value of $C_2+p_1z_1 C_1$
against [Dunne and Schubert I, (1.5)](https://arxiv.org/pdf/hep-th/0205004#page=3),
both pole cancellations in ⟨1⟩1 and rejection of a changed simple pole.
This is a conditional matching calculation, with no separate proof here
of the Ward identity or gauge-parameter cancellation. QED.

**Why a fixed-order polynomial-coefficient linear recurrence is too
restrictive already at two loops.** The following argument concerns
the self-dual renormalised spinor formula. It assumes the cited closed
form, the standard equivalence of P-recursion and D-finiteness and ordinary
point theory for linear complex differential equations.

⟨1⟩1. A P-recursive sequence remains so after a finite shift, geometric
rescaling or division by $(2n+c)!$ with fixed integer $c$. Substitute
in the recurrence and clear the finite products of linear factors.
A convergent generating function of such coefficients is D-finite by
[Stanley, Theorem 1.5](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf#page=2).
Inserting zeros between coefficients, or multiplying by a power of
the variable, preserves D-finiteness by the chain rule. Singularities
of a continued germ are confined to the finite zero set of the leading
ODE coefficient. At one loop the rescaled series for $h^2$ has double
poles at every nonzero $i\pi k$. This precludes P-recursion by the
one-loop formula above.

⟨1⟩2. Put $\kappa=1/(2b)$ and use the Borel map
$\kappa^{-j}\mapsto t^{j-1}/(j-1)!$ for $j>0$. The weak expansion of
$\xi(\kappa)=-\kappa(\psi(\kappa)-\log\kappa+1/(2\kappa))$ has coefficients
$B_{2n}/(2n)$ at $\kappa^{1-2n}$. Thus its Borel image is

$$
 L(t)=\frac{d}{dt}\left(\frac12\coth(t/2)-\frac1t\right)
     =\frac1{t^2}-\frac1{4\sinh^2(t/2)} .
$$

By the beta integral products become convolution. Differentiating in
$\kappa$ multiplies the transform by $-t$. Removing constant factors
and $\kappa^{-2}$ from the two-loop spinor formula leaves
$H(t)=3\int_0^t L(s)L(t-s)\,ds+tL(t)$.
The straight segment gives a regular continuation to $\Re t>0$.
This uses the precise digamma formula, independently of any large-order
interpretation of [Dunne and Schubert II](https://arxiv.org/abs/hep-th/0205005).

⟨1⟩3. Fix an integer $N\ge2$, $\Omega=2\pi N$ and $t=i\Omega+\eta$,
$\eta\downarrow0$ real. Then

$$
 \lim_{\eta\downarrow0}\eta^3 H(i\Omega+\eta)=12\pi i(N-1).
$$

* ⟨2⟩1. Set $s=xt$. Each interior $a=k/N$, $1\le k<N$ is a collision
  of two double poles with principal parts $-1/(s-2\pi ik)^2$ and
  $-1/(t-s-2\pi i(N-k))^2$. The endpoints have just one singular
  factor since $L(0)=1/12$. Their integrated contributions are
  $O(\eta^{-1})$. The explicit $tL(t)$ is $O(\eta^{-2})$.
* ⟨2⟩2. In disjoint small fixed neighbourhoods of each $a$, set
  $x=a+\eta v/\Omega$. After scaling by $\eta^3$ each integrand is
  bounded by $C(1+v^2)^{-2}$ since $x$ and $1-x$ are bounded below
  there. Dominated convergence gives the contribution per collision
  $$
    i\int_{\mathbb R}
    \frac{dv}{(a+iv)^2(1-a-iv)^2}=4\pi i .
  $$
  Close upwards, where the only pole is $v=ia$ with residue $-2i$.
  Outside the chosen neighbourhoods the interior is uniformly bounded.
  Sum $N-1$ equal contributions and include the factor 3.

⟨1⟩4. By ⟨1⟩3 infinitely many singularities survive convolution,
contradicting ⟨1⟩1 for any hypothesised P-recursion of the two-loop
coefficients. [Borel.lean](Borel.lean) proves uniqueness of the Riccati
recurrence and the finite-bound contradiction given the individual
scaled limits in units of $\pi i$. The residue calculation and the
analytic finite-singularity implication remain paper proofs. QED.

**Scope at three loops.** A rational span of master integrals as in
section 5 controls which analytic constants can occur. It provides
no implication of P-recursion in $n$. Nor does the two-loop obstruction
prove the corresponding impossibility at three loops. The conjecture
$c_n^{(3)}/c_n^{(1)}\to(\alpha\pi)^2/2$ concerns integrated on-shell
coefficients [Dunne and Schubert, discussion of the quenched prediction](https://arxiv.org/pdf/hep-th/0409021#page=14).
Pointwise analyticity, the low orders computed here and the Borel argument
above do not justify that limit.

## 8. Compression, checks and where this route stops

**Claim.** One can transport an integrated numerator to symmetry
representatives *before* multiplying by any power of $U-U_0$. An
obstruction remains for explicit expansion through $n=50$.

⟨1⟩1. Put $T=\sum s_i$ and $S_x=\sinh(bx)/b$, now indexed by duration.
Define $P,Q$ as forward arc times between the two endpoints of the
first and second photon respectively. For both pairings

$$
 U = uv S_T+v S_P S_{T-P}+u S_Q S_{T-Q}+C,
$$

where $C_A=S_{s_0}S_{s_2}S_{s_1+s_3}$ and
$C_X=\sum_i\cosh(bs_i)\prod_{j\ne i}S_{s_j}$.
To see this, expand the affine determinant in the photon edge weights.
Selecting an edge identifies its two endpoints in the quadratic form,
as follows by using their difference as a coordinate of unit Jacobian.
With neither or one selected, compose the remaining segment heat kernels
by the semigroup law around one or two loops. With both selected, A
leaves two self-edges and a two-edge loop. X leaves four parallel edges
with cancelling phases, giving $\prod S_{s_i}\sum H_i$. These are exactly
the four coefficients above. `short_u` checks the resulting Laurent
polynomial against the rooted determinant in [kernel.py](kernel.py).

⟨1⟩2. The dihedral permutations of X act on the two photon times as
induced by the chords. For A use the subgroup independently exchanging
the central segments and exchanging the two branches with their photons.
All preserve $U,U_0$ by ⟨1⟩1. Relabelling the times preserves the mass
exponential and the measure. Thus for an invariant multiplier $D$,
$\int (gP)D=\int P(g^{-1}D)=\int PD$ with the common invariant weight
understood. Sum the coefficients of *all* terms in a numerator orbit
onto its minimum packed exponent. The numerator need not itself be
invariant. This works separately for each spectator count and Wick rank.
Do not evaluate such a folded polynomial at an asymmetric parameter point.

⟨1⟩3. [moments.py](moments.py) uses ⟨1⟩2 before and after the product.
It also combines the different $p$ weights of section 5 ⟨1⟩1 before
multiplication and keeps only one current power of $U-U_0$.
[reduce.py](reduce.py) groups equal scalar indices, processes a
strictly descending rank at a time and sums terminal rational functions
by a binary carry tree. The invariant of a bin of height $j$ is the
sum of $2^j$ inputs. Merging two occupied bins preserves that invariant
by associativity. This limits repeated alignment to a large common
denominator. All operations are exact.

⟨1⟩4. A homogeneous row in six variables of total degree $O(n)$ has
$O(n^5)$ possible exponents by stars and bars. There are $O(n)$ shifts
per target order. Dense multiplication of such rows by nested loops
costs up to $O(n^{10})$ coefficient products per row pair. This coarse
upper bound excludes the cost of integer arithmetic and later rational
IBP. More decisively, the first positive coefficient $\Delta_1=[b^2]U_X$
contains $uvT^3/6$, a term in $u$ alone among the photon variables, and
one in $v$ alone, with all coefficients nonnegative by ⟨1⟩1. Select
$r$ factors of $uvT^3/6$ in $\Delta_1^n$ and split the rest between
one fixed term of each other type. The photon exponents distinguish
all these choices. The remaining electron exponents contain all
compositions of $3r$ shifted by a fixed vector. Thus even the last
denominator power explicitly constructed has at least

$$
 \sum_{r=0}^n(n-r+1){3r+3\choose3}
$$

monomials. At $n=50$ this gives 82,775,771. With the prime product $D$
from section 5, each nonzero integer coefficient is at least
$(D^2/6)^{50}$, with 12,617 bits. Ordinary unshared binary storage for
the coefficients alone would exceed 120 GiB. Merely changing the packed
exponent width cannot make this fit the 3 GB budget. The bound applies
to the explicit polynomial route used here. It leaves open a method
acting directly on integrated functionals or using another representation.
QED.

**Reproduction.** The short check includes recomputation of the integrated
$n=2$ coefficient, rational comparison of both bubble reductions at 21
sets of indices, comparison of the folded and unfolded weighted integrals
at $n=2$, and on-shell pole checks against the stored rows. Use
`/usr/bin/time -v python3 -B predictions.py 4` for the separate
eight-photon run. To exercise the original bubble step on the same
inputs use `integrate("X", 4, mixed=False)` from [reduce.py](reduce.py).
On a Core i7-1365U, Linux x86-64, CPython 3.12.3, both raw sectors and
their combination at $n=4$ took a single observed 221.61 user CPU seconds
and 201,864 KiB maximum RSS before orbit folding, mixed reduction and
balanced summation (code at `abcd6c2`). The optimized run took 69.85 user
CPU seconds and 53,432 KiB maximum RSS. The same optimized algorithm
at $n=6$ used 519.78 user CPU seconds and 282,848 KiB maximum RSS
for both sectors (`python3 -B predictions.py 6` reproduces the work).
These are exploratory observations
on a shared host, excluding Lean, with no speedup estimate for other
inputs. The local script is the separate proof and regression check.

## 9. Exact exchange with other reductions

Run `python3 -B export.py X 2` for JSON or call
`arrays(integrate("X", 2))` using [export.py](export.py) and
[reduce.py](reduce.py). For each key `"1"`, `"G"`, `"B"`, the two integer
arrays encode numerator and denominator in ascending powers of
$\epsilon$. Zero is `[[0],[1]]`. The first nonzero denominator coefficient
is positive. The raw coefficient multiplies $b^{2n}$, includes
$\Gamma(1+\epsilon)^{-L}$, and omits the loop and pairing weights from
section 1. Assemble $2A+X$ and divide by $128\cdot4^n$ to get the common
three-loop coefficient of $z^n$. Sector `two` uses the two-loop conventions.

⟨1⟩1. Every denominator in [rational.py](rational.py) is a positive integer
times a product of primitive linear integer polynomials. Divide the
numerator by each such factor in descending degree when the quotient is
integral with zero remainder. Gauss's lemma ensures this detects every
such factor over the rationals. A failed trial leaves the numerator
unchanged and retains the factor in the denominator.

⟨1⟩2. The remaining primitive factors have primitive product. Cancel the
common integer content and fix the denominator sign. Multiplying both
sides by the original denominator verifies the represented function.
[test_reduction.py](test_reduction.py) checks this identity on the
independent bubble sample. QED.
