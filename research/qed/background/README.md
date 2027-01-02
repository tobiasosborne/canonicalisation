# Three-loop spinor QED in a physical self-dual background

The output here is a **regulated bare integrand** for the one-closed-electron-loop
part of the local 1PI Lagrangian. Three independent field orders are ready for a
vacuum-integral reducer. The method is a formal generator at arbitrary order.
It leaves the three-loop integrations and on-shell subtractions open.

| Input | Order kept | Adjacent AABB | Crossed ABAB | Divisor below |
| --- | --- | ---: | ---: | ---: |
| [z2.json](z2.json) | four photons | 1,293 | 3,637 | 2,048 |
| [z3.json](z3.json) | six photons | 5,181 | 17,193 | 8,192 |
| [z4.json](z4.json) | eight photons | 15,880 | 58,678 | 32,768 |

The same generator takes a [field of rank two](#a-magnetic-field-of-rank-two),
which separates the two quartic invariants at four photons.

## Use the files

Write $b=ef/m^2$, $z=e^2 F_{+\mu\nu}F_+^{\mu\nu}/m^4=4b^2$,
$a=\alpha/\pi=e^2/(4\pi^2)$, $d=4-2\epsilon$ and
$R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon)$. Take $m$ to be
the physical electron mass in these uninserted graphs, $e$ the Thomson
charge, and keep $eF$ fixed. The list entries include the full spin trace
$\operatorname{tr}1=4$. Each list gives the coefficient of **$b^{2n}$ for
one pairing**.

A row contributes `num(d)/den(d)` with integer coefficients in ascending
degree, times the dimensionless Euclidean integral

$$
\int\prod_{k=p,q,r}\frac{d^dk}{\pi^{d/2}}
\prod_{i=1}^6 D_i^{-\mathrm{powers}_i},\qquad
D=(1+p^2,1+(p+q)^2,1+(p+r)^2,1+(p+q+r)^2,q^2,r^2).
$$

Zero and negative powers are intentional. Let $A_n,B_n$ be the two
integrated sums in the order shown above. The contribution is

$$
\boxed{\displaystyle
[z^n]\frac{\mathcal L_{\rm graphs}^{(3)}}{m^4}
= -\frac{a^2R^3}{8\pi^2}
\frac{2 A_n+B_n}{128\,4^n\,\Gamma(1+\epsilon)^3}.}
$$

The gamma divisor disappears if the reducer already divides each
loop integral by $\Gamma(1+\epsilon)$. The factor 2 belongs only on AABB.
No external polarisation multiplicity has been applied.

For example, the first AABB row of [z2.json](z2.json) is
`[-1,3,4,0,1,1]`. It contributes the integrand
$-64(d-2)(d-4)D_1/[d(d-1)(d+2)D_2^3 D_3^4 D_5 D_6]$.
This term vanishes if one sets $d=4$ immediately. Integrated against
a pole, its linear coefficient in $\epsilon$ can contribute to the
finite part (`first_row_evanescent`, `shifted_finite`).

### Replay

Use Bash, Python 3.10+ (standard library) and the repository's pinned Lean
4.37.1 through elan. From any working directory pass the path to
[check.sh](check.sh). It runs only this folder's Lean module and checks.
The default regenerates the four-photon rows, checks all files' digests
and encoding, enumerates labelled words and runs the two-loop tests.
`--full` also regenerates all six-photon rows and runs both independent
momentum probes on them. `--extended` does the same for eight photons.
The flags are independent and can be combined. The generator can write
to a fresh destination.

```bash
bash /absolute/path/to/research/qed/background/check.sh --full --extended
python3 /absolute/path/to/research/qed/background/generate.py 2 /tmp/four.json
python3 /absolute/path/to/research/qed/background/generate.py 3 /tmp/six.json
python3 /absolute/path/to/research/qed/background/generate.py 4 /tmp/eight.json
python3 /absolute/path/to/research/qed/background/generate.py 2 /tmp/plane.json --rank 2
```

### Scale of the computation

Each skeleton uses four propagator symbols, with at most four spin powers
each, before the radial series and the phase derivatives. The table counts
nonzero terms after those derivatives. A key consists of a power of $d$,
four electron powers and a sorted product of edges. The JSON files further
combine rows at identical six-tuples. No labelled words enter that route.

| Field power | AABB trace terms | ABAB trace terms | JSON bytes |
| --- | ---: | ---: | ---: |
| 4 | 16,011 | 17,779 | 389,652 |
| 6 | 123,870 | 134,422 | 2,316,643 |
| 8 | 642,079 | 687,119 | 10,762,098 |

For resource planning, one eight-photon generation and both inverse
checks used CPython 3.12.3 on an i7-1365U, Linux x86-64, a single process
at nice 8 on a shared machine. The generator and oracle are those of
`8d7788d`, the result is in `9cb9a10`. Cumulative elapsed seconds for the
trace, six-dimensional check, scalar output and four-dimensional check
were 78.4, 89.8, 131.8, 161.3 for AABB and 235.5, 261.1, 567.0, 590.2
for ABAB. Peak process RSS was 1,187,524 KiB before JSON serialisation.
This is one observation excluding Lean and final file I/O. Allow additional
memory for the loaded file during a replay. The remaining large step is
expanding the crossed dot products. The cycle recurrence removes the need
to store all rank-16 pairings, while the number of momentum polynomials
still grows quickly.

## Derivation

**Claim.** With the assumptions below, the boxed formula and steps
⟨1⟩1–⟨1⟩7 give the regulated integrand at every $n\ge2$.
[Background.lean](Background.lean) checks the named algebraic steps.
It works over arbitrary rings for operator identities and over the rationals
for scalar polynomial identities. The analytic input and the correspondence
of the Python implementation to the derivation are outside those theorems.

**Assumptions.** Use the Euclidean vectorlike Dirac determinant, Gaussian
photon Wick rule and conventional Wick continuation to the Euler–Heisenberg
Lagrangian. Work coefficientwise in the constant field. Assume
translation and rotation invariant dimensional regularisation, cyclicity of
the integrated operator trace, vanishing integrated total derivatives and
meromorphic continuation of the scalar integrals, including scaleless
integrals set to zero. Auxiliary analytic powers can be used to interpret
the coefficient identities before continuation. No interchange with a
convergent infinite weak-field sum is required.

### ⟨1⟩1. Fix the tensor prescription and the determinant sign

**⟨2⟩1.** In Euclidean coordinates let $F=fJ$, $J_{12}=J_{34}=1$ with
antisymmetric completion and zero outside that plane of four dimensions.
Then $J^2=-P$, $P^2=P$, $\operatorname{tr}_{\rm vec}P=4$ and $J^3=-J$.
Internal photons and momenta, and the metric in
$\{\gamma_\mu,\gamma_\nu\}=2\delta_{\mu\nu}$, are $d$-dimensional.
Use even Clifford traces with $\operatorname{tr}1=4$ and odd traces zero.
This is the physical-external-state prescription with $d-4$ spectator
directions. There is no chiral trace prescription to choose.

**⟨2⟩2.** Set $\nabla=\partial+ieA$, $A_\mu=-F_{\mu\nu}x^\nu/2$ and
$S=(m+\gamma\cdot\nabla)^{-1}$. In the convention for $\mathcal L$ above,
the single-species term is the photon average of the **positive**
$\operatorname{Tr}\log(m+\gamma\cdot\nabla+ie\gamma\cdot a_{\rm ph})$
per Euclidean volume. The Euclidean effective action density has the
opposite sign. One can check the continuation by squaring the free
background operator. The logarithm has proper-time weight $-1/(2s)$
and spin trace $4(bs\coth bs)^2$ after extracting the free Gaussian
and rescaling proper time. At $d=4$, the $b^4$ coefficient of
$\mathcal L^{(1)}/m^4$ is therefore $-1/(120\pi^2)$.

**⟨2⟩3.** Expand the logarithm about $S$. Its second-order term has
$-(ie)^2/2=+e^2/2$ and its fourth-order term has $-(ie)^4/4=-e^4/4$.
Extra determinants would carry extra powers of the species count. Each
retained diagram has an oriented spanning electron circle. Cutting one
electron edge leaves a connected path, and cutting a photon leaves the
circle. This proves 1PI in this sector. QED.

### ⟨1⟩2. Count the pairings, remove the longitudinal photon and fix units

**⟨2⟩1.** By ⟨1⟩1, pairing four ordered photon vertices amounts to choosing
the partner of the first vertex. The remaining two must pair. The rooted
words are AABB, ABAB and ABBA. A cyclic shift and dummy renaming identify
the last with the first under the trace. Thus the sum is $2A+B$
(`partner_bijective`, `wick_sum`). There is no further orientation division.
The $1/4$ in the logarithm already accounts for the cyclic root.

**⟨2⟩2.** Start with
$D_{\mu\nu}(q)=[\delta_{\mu\nu}-(1-\xi)q_\mu q_\nu/q^2]/q^2$.
For a scalar plane wave $H$ and $D_f=S^{-1}$, the contracted vertex is
proportional to $[D_f,H]$. Before any other photon vertex $V$ it gives

$$
 S[D_f,H]SV = [H,SV],\qquad HV=VH .
$$

Summing the placements relative to the remaining ordered vertices
gives the commutator with their entire product. Its cyclic trace is zero.
This holds for either photon with the other polarisation arbitrary.
The placement sum uses all three pairings from ⟨2⟩1, so gauge independence
is a statement about the sum. We emit Feynman gauge, $\xi=1$.
See `ward_difference`, `contracted_vertex`, `telescoping` and
`longitudinal_zero`.

**⟨2⟩3.** Scale momenta by $m$. In the four-dimensional density convention
each loop gives $(4\pi\mu^2/m^2)^\epsilon/(16\pi^2)$ times the stated
measure, with the overall dimension restored by $m^4$. Equivalently
there is one $\mu^{2\epsilon}$ converting the density and one per pair
of dimensionally continued internal charge vertices. By ⟨1⟩1 and
$e^2=4\pi^2 a$, after extracting $-a^{L-1}/(8\pi^2)$ the two-loop
multiplier is $-1/16$ and the three-loop multiplier $+1/128$
(`loop_factors`). Finally $b^{2n}=z^n/4^n$. This proves the prefactor
given the trace integrands. QED.

### ⟨1⟩3. Keep the Wilson phase and route the photons

**⟨2⟩1.** In dimensionless variables put $\Pi=-i\nabla/m$ and $w=ib$.
Then $[\Pi_\mu,\Pi_\nu]=-wJ_{\mu\nu}$ is central. Multiplying two
Fourier exponentials gives
$e^{iu\cdot\Pi}e^{iv\cdot\Pi}=
 e^{w uJv/2} e^{i(u+v)\cdot\Pi}$ by the central commutator formula.
Consequently multiplication of their Weyl symbols is

$$
 U\star V =
 U\exp\!\left[-\frac{w}{2}
 \overleftarrow{\partial}_k J\overrightarrow{\partial}_k\right]V .
$$

In position space the straight parallel transporter is
$\exp[-ie\int_y^x A]=\exp[ie\,xFy/2]$. Around the polygon it gives the
flux phase, generally nontrivial for four vertices. The same flux enters
the star product. Including another phase would count it twice.
The magnetic Weyl construction is developed by
[Măntoiu and Purice, sections 3–4](https://arxiv.org/pdf/math-ph/0401043#page=12).

**⟨2⟩2.** A photon $e^{-iqx}$ moves through a function of $\Pi$ by
shifting its argument by $+q$. Move the four plane waves to the right,
where their total momentum vanishes. The symbols in order are
$\gamma_{\ell_0} S(k_0),\ldots,\gamma_{\ell_3} S(k_3)$, with repeated
letters contracted. Hereafter $S(k)$ denotes the dimensionless symbol.

| Word | $k_0$ | $k_1$ | $k_2$ | $k_3$ |
| --- | --- | --- | --- | --- |
| AABB | $p+q$ | $p$ | $p+r$ | $p$ |
| ABAB | $p+q$ | $p+q+r$ | $p+r$ | $p$ |

**⟨2⟩3.** Treat the four $k_i$ as independent for differentiation.
All four factors together have phase generator
$L=\sum_{i<j}\partial_i J\partial_j$. By ⟨2⟩1 we may first form the
two ordered pairs. Define $Q=\partial_0J\partial_1+\partial_2J\partial_3$.
Then $L-Q=(\partial_0+\partial_1)J(\partial_2+\partial_3)$ differentiates
the two entire blocks. After routing, integrating once by parts in $p$
puts two commuting derivatives on one block, annihilated by $J$
(`mixed_zero`). Thus $\int L X=\int Q X$ for any such tensor $X$.
Since $LQ=QL$, induction proves the same for every power
(`paired_power`, `paired_series`). For two vertices the whole phase
integrates away.

**⟨2⟩4.** Write $T=[\operatorname{tr}\prod_i \gamma_{\ell_i}S(k_i)]$
using ordinary ordered multiplication. The exact coefficient before
tensor projection is

$$
 \frac{(-1)^n}{q^2 r^2}
 \sum_{j=0}^{2n}\frac{(-1/2)^j}{j!}
       Q^j [w^{2n-j}]T .
$$

Apply the routing table only after these derivatives. The sign
$(-1)^n$ converts $w^{2n}$ to $b^{2n}$. This establishes the phase
rule used by [integrand.py](integrand.py). QED.

### ⟨1⟩4. Solve the propagator once for every field order

**⟨2⟩1.** Put $B=J_{\mu\nu}\gamma_\mu\gamma_\nu/2
=\gamma_1\gamma_2+\gamma_3\gamma_4$. By ⟨1⟩3 and the Clifford relation,
$(\gamma\cdot\Pi)^2=\Pi^2-wB$. Thus the inverse Dirac operator is
$(1-i\gamma\cdot\Pi)$ times the proper-time integral of
$\exp[-s(1+\Pi^2-wB)]$.

**⟨2⟩2.** For the symbol $g$ of $\exp(-s\Pi^2)$ write
$g=A(s)\exp[-s k(1-P)k-h(s)kPk]$. The linear term of $k^2\star g$
vanishes by antisymmetry. Its second-order term is
$w^2\Delta_P g/4$, and the higher derivatives of $k^2$ vanish.
Because the projected Laplacian gives $(-8h+4h^2kPk)g$, the heat
equation $\partial_s g=-k^2\star g$ with $g(0)=1$ reduces to

$$
 h'=1+w^2 h^2,\quad A'/A=2w^2 h,\quad
 h=\tan(ws)/w,\quad A=\sec^2(ws).
$$

Theorem `scalar_heat` checks the resulting scalar polynomial identity.
The spectator Gaussian retained its free width $s$. In particular the
coefficient 8 here comes from the rank of $P$, independent of $d$.

**⟨2⟩3.** The two bivectors in $B$ commute and square to $-1$. Hence
$B^3=-4B$ and $\gamma_1\gamma_2\gamma_3\gamma_4=1+B^2/2$
(`spin_cubic` and `spin_quadratic`). Multiply $A$ by $\exp(wsB)$
and apply the left Dirac numerator with the star rule from ⟨1⟩3.
Writing $t=\tan(ws)$ and $\not v=\gamma\cdot v$, the result is

$$
 S(k)=\int_0^\infty ds\ e^{-s(1+k^2)+(h-s)kJ^2k}
 [1-i(\not k+t\,\gamma\cdot Jk)]\,
 [1+t B+t^2(1+B^2/2)] .
$$

At zero field this gives $(1-i\not k)/(1+k^2)$. The heat equation
and left multiplication demonstrate the inverse property. Uniqueness
also follows order by order by inverting the free Dirac operator
(`solve_exact` and `solve_unique`).

**⟨2⟩4.** For each spin power $u=0,1,2,3$ and $\ell\ge0$, compute

$$
 c_{j,u,\ell}=[x^j]\tan^u x\ (\tan x/x-1)^\ell .
$$

In the radial integral this is accompanied by $s^{j+\ell}$.
The term at order $w^j$ is consequently
$c_{j,u,\ell}(j+\ell)!(kJ^2k)^\ell/
[\ell!(1+k^2)^{1+j+\ell}]$. Since $2\ell+u\le j$ on the support,
the truncation is exact. `radial` computes tangent by
$t'=1+t^2$ with variable $x$ and $t(0)=0$ (`tangent_unique`).
This completes the propagator expansion. QED.

### ⟨1⟩5. Reduce the Clifford word and operate on scalar edges

**⟨2⟩1.** By the Clifford relation,
$[B,\not v]=2\gamma\cdot Jv$. Passing $B^r$ through a vector slash
therefore gives
$\sum_{j=0}^r\binom rj 2^j(\gamma\cdot J^jv)B^{r-j}$ for $r=0,1,2$
(`push_spin_two`). Apply ⟨1⟩4's cubic after each multiplication.
At most two copies of $B$ survive on the right, independent of order.
For a contracted pair of photon gammas decorated with $J^u,J^v$,
the edge is $J^u(J^v)^T=(-1)^v J^{u+v}$.

**⟨2⟩2.** Anticommute the leftmost gamma around the trace.
For even length, cyclicity moves the last term back with a minus
sign. Divide by two and pair slot 0 with each slot $j>0$, with
sign $(-1)^{j-1}$ (`clifford_move`, `clifford_trace`). Trace the empty
word as 4. Joining adjacent index links composes their $J$ powers,
transposing each link traversed backwards. A closed link with power
zero gives $d$, an odd power gives zero and power $2s>0$ gives
$4(-1)^s$. Each recursive step removes two slots. In particular a
closed metric loop and a closed $J^2$ loop have different dimensions.

**⟨2⟩3.** What remains is a polynomial in $d$, inverse electron
denominators and scalar edges $E_{ij}^{u}=k_iJ^uk_j$, $u=0,1,2$.
Differentiate both ends of each edge and each radial denominator.
For example,

$$
 \partial_i(1+k_i^2)^{-s}=-2s k_i(1+k_i^2)^{-s-1},\qquad
 (J^u k_a)^T J(J^v k_b)=(-1)^u E_{ab}^{u+1+v}.
$$

If the second derivative hits the free vector left by the first, the
mixed Hessian contributes $\partial_i J\partial_j E^1_{ij}=4$
for $i\ne j$. Omitting this term would lose a phase contraction.
These are exactly `gradients` and `phase_step`.

**⟨2⟩4.** For $N=2n$ put $T_i=[w^i]T$. Start at $H_N=T_0$ and use
$H_{j-1}=T_{N-j+1}-QH_j/(2j)$ for $j=N,\ldots,1$.
Each term $T_{N-k}$ is acted on by $Q$ exactly $k$ times, picking
up $(-1/2)^k/k!$. Hence $H_0$ is the sum in ⟨1⟩3.
`dressed` keeps the common denominator outside the derivative table.
Theorems `multiplier_weight` and `horner_exact` verify this accumulation
for a linear derivative operator. It avoids applying the same derivative
separately to each contribution.
QED.

### ⟨1⟩6. Average the rank-four field in dimension $d$

**⟨2⟩1.** After routing, the denominators are rotational scalars.
By a simultaneous change of all loop variables we can average
$J\mapsto OJO^T$ over $O(d)$ inside the integral. The physical $J$
itself is fixed. This is a tensor reduction valid under integration,
not a pointwise substitution at fixed loop directions. First do the
algebra at sufficiently large integer $d$, where pair tensors are
independent, then continue the rational coefficients. The invariant
tensor theorem and Haar projection are standard inputs, see
[Collins and Śniady, section 3](https://arxiv.org/pdf/math-ph/0402073).
We use the full orthogonal group because the loop measure and scalar
denominators allow reflections. There is no pseudoscalar in the trace
requiring an orientation of the spectator space.

**⟨2⟩2.** Split $J^2$ into two $J$ nodes joined by an internal index.
For $s$ copies of $J$, a pairing $\tau$ of the $2s$ slots defines a
product of metrics $\delta_\tau$. Superimpose it with the $s$ directed
node edges. Each alternating cycle of length $k$ in nodes gives
$\operatorname{tr}_{\rm vec} J^k$ times the sign from reversing arrows.
An odd cycle reverses to itself with opposite sign, hence its
coefficient vanishes. For the other pairings let $\lambda(\tau)$ be
the sorted even cycle lengths and $\sigma_\tau$ the orientation sign.
Permuting identical nodes and flipping individual arrows shows that
the average has the form
$\sum_\tau \delta_\tau\,\sigma_\tau c_{\lambda(\tau)}$.
Odd total $s$ vanishes as well.

**⟨2⟩3.** Contract with one representative $\rho$ of each surviving
type. Each component of the two delta matchings produces one factor
$d$. The system used in [angular.py](angular.py) is

$$
 \sum_\tau d^{\#\mathrm{components}(\rho,\tau)}
      \sigma_\tau c_{\lambda(\tau)}
 =\sigma_\rho\,4^{\#\lambda(\rho)}(-1)^{s/2}.
$$

The only degree-$s$ term in each equation is $\tau=\rho$. Thus the
determinant is nonzero as a polynomial, and the reduced equations
determine the average uniquely over $\mathbb Q(d)$.

There is a useful safeguard here. For integer $d\ge\max(4,s)$, assign
a distinct coordinate to each pair of a chosen matching. Only that
matching evaluates to one on the assignment. This proves independence
of all the metric tensors there. Orthogonal invariance supplies spanning.
The rational solution agrees with the Haar moments at infinitely many
such dimensions, and a nonzero polynomial has only finitely many roots.
Consequently any other rational continuation of these tensor coefficients
is identical. This argument applies to the **tensor algebra**. It does
not infer a meromorphic Feynman integral from its integer samples.

At exceptional integer dimensions, metric tensors can become dependent.
We never invert a specialised singular matrix. Work over $\mathbb Q(d)$,
cancel common factors, substitute $d=4-2\epsilon$ and expand as Laurent
series, including possible spurious poles until the sum is formed.
For the orders supplied here the cancelled common tensor denominators
are nonzero at 4. For example, at six and eight nodes the denominators
are the previous ones multiplied respectively by $(d+3)(d+4)$ and
$d(d-1)(d+5)(d+6)$. A regular representative at $d=4$ need not be
the only expansion of the tensor in four-dimensional metric products.

At $s=2$ the solution gives
$\langle J_{ij}J_{kl}\rangle=
4(\delta_{ik}\delta_{jl}-\delta_{il}\delta_{jk})/[d(d-1)]$.
At $s=4$ the two numerators for $(2,2),(4)$ are
$16(d^2-3d+5),4(d^2-9d+8)$ over
$d(d-1)(d-2)(d-3)(d+1)(d+2)$. The polynomial equations and
uniqueness are checked by `projection4_polynomial`,
`projection4_solves` and `projection4_unique`. The three
six-node equations are checked by `projection6_polynomial`.

**⟨2⟩4.** Ordinarily projecting an eight-node input would enumerate
$15!!=2{,}027{,}025$ matchings. [cycles.py](cycles.py) instead deletes
two delta edges in one positive cycle. For a two-cycle contraction
the tensor reduces by $\operatorname{tr}J^2=-4$. For a longer cycle
it reduces by $J^3=-J$. The remaining tensor has $s-2$ nodes with known
coefficients. Compute the coefficient of the induced residual matching.
Each deleted edge $(i,j)$ has exactly two kinds of preimage.

1. The original matching paired $i,j$, giving a closed sum $d$.
2. It connected $i,j$ to opposite ends of some residual matched edge,
   with either assignment. The new delta joins those ends.

Every matching has exactly one such decomposition for a given edge.
Restore twice. Only the original cycle partition contributes at degree
two in $d$, so again the system is generically invertible. This gives
five equations at eight nodes. Theorem `projection8_polynomial` verifies
all five polynomial identities. For a precontracted $J^2$ restore a
single internal edge by the same rule. Cache mixed cycles modulo cyclic
shift, permutation and reversal with sign $(-1)^{\sum u}$ for a path
of powers $u$. If reversal fixes a cycle with negative sign, discard it.

**⟨2⟩5.** To evaluate on momenta, follow the free end of the current
path. It either closes against the start or joins one of the two ends of
an unused node, reversing that node if necessary. Append the resulting
ordinary dot product and recurse. Each choice fixes exactly one delta
edge. By induction on the number of unpaired ends, these cases are
disjoint and exhaustive. Identical vector labels can merge coefficients
after the choice. This produces the same moment as ⟨2⟩3 without storing
the pairing expansion. QED.

### ⟨1⟩7. Emit the scalar family and polarise the local answer

**⟨2⟩1.** By ⟨1⟩6 the remaining numerator uses full scalar products.
Recover $2p\cdot q=D_2-D_1-D_5$, $2p\cdot r=D_3-D_1-D_6$ and
$2q\cdot r=D_4-D_2-D_3+D_1$. These identities and their inverse
are `recover_family` and `family_recover`. For example
$2(p+q)\cdot(p+r)=D_1+D_4-D_5-D_6-2$ (`opposite_corners`).
The repeated $p$ propagators of AABB add their powers, and $D_4$
can occur in its numerator only.

**⟨2⟩2.** Each replacement of one dot removes a factor. Adding rows
with identical residual dots and powers respects linearity, even when
a denominator is completely cancelled. Thus [generate.py](generate.py)
terminates at a finite list for fixed order given enough resources. No
IBP or graph symmetry between different routings is required. Singular
polynomial systems, failed exact divisions or resource exhaustion do
not establish a coefficient. The CLI constructs both lists before writing
them. The general construction has no practical high-order runtime bound.

**⟨2⟩3.** With $F=\sum_i t_i F_i^+$, the coefficient of
$\prod_{i=1}^{2n}t_i$ in $m^4 c_n z^n$ is
$m^4 c_n(e^2/m^4)^n 2^n n!\sum_{\rm pairings}\prod_{ij}(F_i^+\cdot F_j^+)$.
A fixed pairing allows $n!$ orders and two orientations per pair
(`polarisation_weight`). Here $F_i^+$ is the projected external field
strength, including the Fourier derivative in the chosen wave convention.
Replacing $\varepsilon_i$ by $k_i$ annihilates its exterior product.
This gives the local action vertex before the overall S-matrix factor.
It omits photon-reducible exchange and sectors with further electron loops.
Together with ⟨1⟩2 this proves the claim. QED.

## Independent checks and boundaries

### ⟨1⟩8. Check the inverse, phase, tensor average and multiplicity

**Claim.** The following finite comparisons can detect a dropped flux
phase, a frozen evanescent coefficient and an erroneous pairing weight.
They are evidence about the implemented rows, not a proof of every row
from the Dirac determinant.

**⟨2⟩1.** [oracle.py](oracle.py) uses a real Clifford basis
$e_j=i\gamma_j$, $e_j^2=-1$ and explicit bit masks. It inverts in the
four physical Taylor variables $x$ about integer momenta, with
$u=ib/2$. By the linear-symbol rule of ⟨1⟩3 it solves

$$
 [1+e\cdot(k+x)-u\,e\cdot J\partial_x]X=Y .
$$

At coefficient $(n,\beta)$ the free inverse multiplies the source,
minus terms of Taylor degree $|\beta|-1$ at order $n$, plus derivative
terms at $(n-1,|\beta|+1)$. Thus $n+|\beta|\le N$ is a sufficient
triangle. First take $Y=1$, then use the other propagator with one
explicit vertex as source. This yields each ordered pair independently
of the tangent expansion, the trace recursion and the phase exponential.
`solve_exact` and `solve_unique` give the formal inverse step. Four
vertex factors $i$ cancel. Integer scaling by the common electron
denominator to power $2n+|\beta|+\text{depth}$ clears all fractions.
A scalar-part extraction times 4 gives the normalised spin trace
even at $d=6$, where using the trace of an unscaled irreducible
representation would instead give 8.

**⟨2⟩2.** At $d=6$ compare before angular reduction at
$p=(1,2,-1,0,1,-1)$, $q=(-2,1,1,-1,0,1)$, $r=(0,-2,-1,1,1,0)$.
Both spectator components and spectator photon indices participate.
At $d=4$ truncate these vectors to their first four entries. Their
span has dimension at most three. A reflection fixing that span
exchanges the two dualities. Thus the orthogonal average is the
self-dual sphere average. Evaluate both JSON lists there, including
the two photon denominators, and compare to the direct inverse with
the same denominators. `checks.py` prints the traces after clearing
$q^2r^2$ on both sides.

The sphere cubatures use the directions in the cubic orbits of
$(1,0,0),(1,1,0),(1,1,1),(2,1,1)$ after normalising and identifying
antipodes. Their total orbit weights in this order are
$(2/5,0,3/5,0)$ at degree four, $(10,16,9,0)/35$ at six and
$(6,8,-3,24)/35$ at eight. To verify exactness, symmetrise any
monomial over sign changes and permutations. With the three squared
components summing to one, through degree eight it suffices to integrate
$1,e_2,e_3,e_2^2$, with $e_i$ the elementary symmetric functions of
those squares. The uniform sphere moments are $1,1/5,1/105,1/21$
respectively. The displayed weights reproduce them through each
claimed degree. The code compensates for unnormalised integer directions
using homogeneity in $J$.

**⟨2⟩3.** [rotations.py](rotations.py) gives an additional check of
⟨1⟩6 at $d=7,9$ completely separate from the delta expansion. Let
$G_{ij}=v_i\cdot v_j$ for three fixed vectors and $X_{ij}=v_i P v_j$.
For a random four-plane, the infinitesimal rotations of $P$ act by
$[E_{ab},P]$, where $E_{ab}$ is a unit coordinate-plane skew generator.
Write $L=\sum_{a<b}D_{ab}^2$ and
$\Gamma(f,g)=\sum_{a<b}D_{ab}f\,D_{ab}g$. Contracting
$\sum E_{ab,ij}E_{ab,kl}=\delta_{ik}\delta_{jl}-\delta_{il}\delta_{jk}$
and using $P^2=P$ gives

$$
 L X_{ij}=-2dX_{ij}+8G_{ij},\quad
 \Gamma(X_{ij},X_{kl})=
 G_{ik}X_{jl}+G_{il}X_{jk}+G_{jk}X_{il}+G_{jl}X_{ik}
 -2(X_{ik}X_{jl}+X_{il}X_{jk}).
$$

By invariance $\mathbb E L(\prod X)=0$. Use $L$ on each factor and
$2\Gamma$ once per unordered pair. This yields a linear system on
dot monomials with the same multiset of endpoints. Its leading matrix
at degree $m$ is $md$ times the identity after division by $-2$,
and its source uses only degree $m-1$. The executable solves it
with exact Gaussian elimination from $\mathbb E1=1$.

Given the plane, $J$ is a uniform duality direction. The projected
four-volume of four vectors from this span is zero. The contraction
of the three unit self-dual basis matrices therefore gives
$X_{ik}X_{jl}-X_{il}X_{jk}$. The even $2h$-point sphere moment sums
all pairings of these contractions divided by $(2h+1)!!$, as follows
by polarising $\mathbb E(t\cdot U)^{2h}=|t|^{2h}/(2h+1)$ for a unit
three-dimensional sphere direction $U$. This gives exactly the
`conditional` recurrence. Replace every $J^2$ by $-P$.
At each test dimension we compare 1,374 distinct monomials of total
field degrees 2, 4, 6 and 8 on a fixed nonsingular Gram matrix.
The two delta reductions also agree symbolically on every nonzero
pure-$J$ matching coefficient through six factors.

**⟨2⟩4.** [checks.py](checks.py) pins external label zero on an
oriented circle, places the four internal endpoints among $N+3$
slots, pairs the first with one of the other three and permutes the
remaining labels. All words have a unique such description. Each
pairing has $\binom{N+3}4 (N-1)!$ words. Enumeration finds 420 adjacent
and 210 crossed at $N=4$, then 30,240 and 15,120 at $N=6$.
This checks the weights independently of the field calculation. It
does not assign a separate loop integral to each labelled word.
As a separate cyclicity test we rotate AABB to ABBA at order $b^2$
and rotate the derivative pairs to $(3,0),(1,2)$. The routed scalar
tables agree exactly. Reversing just the first derivative pair must
break the equality.
The two four-photon inverse tests both detect removal of the phase.
The checker also changes a numerator coefficient and requires a
changed probe. QED.

### ⟨1⟩9. Check normalisation and the evanescent prescription at two loops

**Claim.** The same projector and spin code reproduce three independently
known on-shell weak-field coefficients.

**⟨2⟩1.** Use the two-letter word AA, $k_0=p+q,k_1=p$.
By ⟨1⟩3 the integrated phase is trivial. For positive electron powers
$u,v$ and photon power $c$, the sunset integral is

$$
 \frac{\Gamma(d/2-c)}{\Gamma(d/2)}
 \frac{\Gamma(u+c-d/2)\Gamma(v+c-d/2)\Gamma(u+v+c-d)}
 {\Gamma(u)\Gamma(v)\Gamma(u+v+2c-d)} .
$$

Indeed the two-loop Gaussian has determinant $st+\ell(s+t)$.
Integrating the photon parameter $\ell$ gives a beta integral, then
$s+t$ and $s/(s+t)$ give a gamma and a beta integral respectively.
Continue in $c$ to numerator powers. Missing electron lines give a
scaleless photon integration. `sunset` divides by $\Gamma(1+\epsilon)^2$
before exact Laurent arithmetic.

**⟨2⟩2.** Remove $-m^4a R^2/(8\pi^2)$ and use the $-1/16$ multiplier
from ⟨1⟩2. The normalized one-loop $b^{2n}$ coefficient is
$[x^{2n}](x\coth x)^2(1+\epsilon)_{2n-3}$, with the rising factorial
from proper time. At fixed $eF,\mu$, multiply it by
$(4-4n-2\epsilon)\,[-(3-2\epsilon)/(4\epsilon(1-2\epsilon))]$
for the one-loop on-shell mass insertion. This uses the pole-mass
self-energy as input. The first factor differentiates both $b^{2n}$
and the dimensionally regulated mass scaling. For the importance of
this finite mass convention see
[Fliegner et al.](https://arxiv.org/abs/hep-th/9704194) and
[Dunne and Schubert](https://arxiv.org/abs/hep-th/9907190).

| Power | Bare through finite order | After the insertion |
| --- | --- | --- |
| $b^4$ | $-1/(5\epsilon)-3/20$ | $5/12$ |
| $b^6$ | $8/(21\epsilon)+263/315$ | $-7/15$ |
| $b^8$ | $-8/(5\epsilon)-7313/1575$ | $2221/1575$ |

These agree with [Dunne and Schubert, Eqs. (5.17), (5.19) and (5.21)](https://arxiv.org/pdf/hep-th/0205004#page=18)
after converting couplings and $z=4b^2$. In particular the four-photon
ratio to the one-loop answer is $25a/4$.

**⟨2⟩3.** Freezing the trace and tensor coefficients at $d=4$ before
multiplication by the sunset gives $47/60$ in place of $5/12$.
The pole still cancels. This makes the failure detectable only at
finite order in this example. In the actual inputs no term proportional
to $d-4$ is dropped. Internal gamma contractions use $d$, the scalar
heat kernel uses exactly four active coordinates and $d-4$ spectators,
and angular weights are rational in $d$. No additional finite
“evanescent correction” is to be applied to these rows in this scheme.
A different scheme, such as a four-component photon sum, would require
separate matching. QED.

## A magnetic field of rank two

The self-dual field measures one combination of the two quartic
invariants. A field in a single plane measures another. Its coefficient
is a prediction for the [labelled mixed-helicity sum](../labelled/README.md#a-check-without-labelled-diagrams),
made without labelled diagrams.

### ⟨1⟩10. Replace the four-plane by one plane

**Assume** the hypotheses of ⟨1⟩1. Let $F=fJ$ with $J_{12}=-J_{21}=1$
and all other entries zero, a constant magnetic field of strength $f$.

**Claim.** Steps ⟨1⟩1–⟨1⟩7 hold with the rank $\rho=2$ in the places
listed below. The trace $\operatorname{tr}1=4$, the pairings, the units
and the routing do not change.

**⟨2⟩1. Propagator.** The physical squared momentum now has two
components, so the Laplacian in ⟨1⟩4⟨2⟩2 gives $(-4h+4h^2kPk)g$. Hence
$h=\tan(ws)/w$ as before and $A'/A=w^2h$, so $A=\sec(ws)$
(`scalar_heat_plane`). Here $B=\gamma_1\gamma_2$ and $B^2=-1$. Therefore
$A\exp(wsB)=1+tB$ with $t=\tan(ws)$ (`spin_plane`). The quadratic term
$t^2(1+B^2/2)$ of the self-dual field is absent, and each electron line
carries at most two powers of $t$ instead of three.

**⟨2⟩2. Three places where the rank enters.** A closed $J^{2s}$ loop in
the Clifford trace is $\operatorname{tr}_{\rm vec}J^{2s}=(-1)^s\rho$. The
mixed Hessian is $\partial_iJ\partial_jE^1_{ij}=\rho$. The moment
equations of ⟨1⟩6 have $\rho$ for each closed cycle on the right-hand
side. The empty Clifford word is still 4. These are the vector trace of
$P$ and the trace of the spinor identity, which coincide only for the
self-dual field.

**⟨2⟩3. Moments.** At $s=2$ the average is $\rho/4$ times the one in
⟨1⟩6. At $s=4$ the numerators for $(2,2),(4)$ are $4,2$ over
$d(d-1)(d+1)(d+2)$ (`plane_moments`). The solvability argument of
⟨1⟩6⟨2⟩3 did not use the rank.

**⟨2⟩4. Invariants.** With $X=F_{\mu\nu}F_{\mu\nu}$ and
$Y=F_{\mu\nu}\widetilde F_{\mu\nu}$, one plane has $X=2f^2$ and $Y=0$. The
self-dual field has $X=4f^2$ and $Y^2=-X^2$ after continuation to
Minkowski signature. QED.

**⟨2⟩5. Checks.** All of these are in [checks.py](checks.py).

- At a point with spectator momenta in $d=6$ the trace equals that of the
  direct inverse of ⟨1⟩8. In $d=4$ the scalar rows equal its average
  over all planes. For this write $J=(s+a)/2$ with independent unit
  self-dual and anti-self-dual $s,a$. The quartic trace splits by its degree
  in $a$, odd degrees vanish, and the cubature of ⟨1⟩8⟨2⟩2 integrates the
  rest exactly (`plane4` in [oracle.py](oracle.py)).
- Taking the spinor trace equal to the rank halves the result. Using 4 for
  the closed loops, or the moments of the self-dual field, changes it.
  Each of these errors is rejected.
- At order $b^2$ every scalar row is half the self-dual one.
- At two loops the absolute normalisation follows from $-\frac1{45}$,
  the coefficient of $x^4$ in $x\coth x$. The bare value
  $1/(15\epsilon)+73/810$ becomes $-8/81=-\frac1{45}\cdot\frac{40}9$ after the
  mass insertion. The factor $40/9$ is the shift of $X^2$ found
  [with two independent planes](../twoloop/README.md).

The reduced three-loop result is stored as
[plane.first.json](../masters/plane.first.json) with the
[digest](../masters/plane.first.sha256) of its input. The input takes two seconds to
regenerate and is not stored.

## What remains open

Integrate and reduce the rows, keep enough Laurent orders of all factors,
and add the complete on-shell counterterms before calling any three-loop
coefficient physical. At fixed $eF$ an $L$-loop bare monomial has mass
derivative factor $4-4n-2L\epsilon$. The one- and two-loop actions
must be re-expanded to the required mass order. The vacuum and Maxwell
terms are outside the $n\ge2$ projection. Here $eF$ is the Ward-invariant
background product. Charge renormalisation of an internal photon through
a further closed electron loop belongs to another species sector.

The independent checks above concern the integrands, counts and lower-loop
normalisation. They do not prove a three-loop master basis, forest
subtractions, an integrated coefficient or a high-multiplicity recurrence.
The [single-loop three-loop calculation of Huet, Rausch de Traubenberg
and Schubert](https://arxiv.org/abs/1812.08380) treats 1+1 dimensions.
The [2026 massive light-by-light expansion](https://arxiv.org/abs/2604.00099)
treats two-loop amplitudes, and the [three-loop massless calculation](https://arxiv.org/abs/2603.22423)
has different kinematics and masses. None is used as a value for these
four-dimensional massive integrals. Photon-reducible terms require a
separate calculation, as illustrated by
[Edwards et al.](https://arxiv.org/abs/1807.10697).
