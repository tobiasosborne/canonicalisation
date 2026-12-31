# A generating system for the one-circuit Euler–Heisenberg integrand

**Result.** Each of the two bare three-loop kernels has one field-dependent
denominator $U(b)^4$. Its numerator and $U$ are finite sums of powers of
$b$ times exponentials of linear forms in the four massive proper times.
Negative powers cancel locally at zero. Consequently one triangular
convolution, with a nonzero constant pivot, gives *every* multiplicity at
fixed times. At order $b^{2n}$ only powers of the zero-field graph polynomial
survive in denominators. The trace retains every power of $d-4$.

This solves a coefficient problem **before integration**. A value at one
point, even through $N=100$, is neither a renormalised amplitude nor
evidence for the proposed large-order ratio.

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

Reproduce with `python3 predictions.py 2 3`. The two individual sector
rows in [predictions.py](predictions.py) are raw integrated $b^{2n}$
coefficients with only $\Gamma(1+\epsilon)^{-3}$ applied.
