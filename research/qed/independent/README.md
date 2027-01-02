# A second derivation of the crossed projections

Two inputs of the [matching calculation](../matching/periods.md) have no
direct integration behind them at high order. One is the coefficient
of the massive banana, the column `B_lead` of
[coefficients.csv](../crossed/coefficients.csv), at every $n$ from 2 to 50.
The other is the set of ultraviolet data behind the
[local subtraction](../subtraction/README.md) of the crossed diagram.
This package derives both again, with code that does not import the
programs it checks. All 49 banana coefficients agree exactly. So do the
232 modes of the physical trace, the parent traces in $d=4$ to $8$ and the
signed minors.

It does **not** integrate the finite part $X_r$ again. See
[what is not checked](#what-is-not-checked).

## Run it

Python 3.10+ and the pinned Lean toolchain suffice.

```bash
bash research/qed/independent/check.sh
python3 -B research/qed/independent/audit.py
```

The first command takes about 15 seconds with four processes (35 to 40 CPU
seconds on a shared i7-1365U). It compiles the Lean files, replays the residues in
the kernel, runs the audit and then the [mutations](checks.py).
The second runs only the comparisons. Any mismatch raises an error and no
partial result is reported.

## What is independent

| Quantity | How it is found here | Compared with | Shared with the producer |
| --- | --- | --- | --- |
| Modes of the $d=4$ ABAB trace by Wick rank, photon powers and four frequencies | [cartesian.py](cartesian.py). Explicit $4\times4$ gamma matrices, and cofactors of the circuit matrix with vertex 0 removed | all 232 entries of [crossed/modes.py](../crossed/modes.py) | The heat kernel in a constant field and the Wick expansion in Schwinger times |
| Coefficient $V(0)$ of the banana, $n=2$ to $50$ | [projection.py](projection.py). Another radial variable, arcs from a differential equation, residues in $T=\tanh(b/2)$ | `B_lead` in [coefficients.csv](../crossed/coefficients.csv) | The signed dual moments of [banana.md §2](../crossed/banana.md#2-dual-moments-without-expanding-the-time-monomials) and the cut that defines $V$ |
| Trace with one long electron edge, in generic $d$ | [uv.py](uv.py). Clifford identities, and separately matrices in $d=4$ to $8$ | routes of [series/kernel.py](../series/kernel.py), 24 signed keys per dimension | The choice of parent faces and the heat kernel |
| Determinant and six marked minors, all signs and phases | Finite differences of the $3\times3$ matrix, [uv.py](uv.py) | `minors` in [series/kernel.py](../series/kernel.py) | The circuit itself |
| Degrees of divergence on 63 sets of short times | Census of the minors found here, [uv.py](uv.py) and Lean | the eight faces of [subtraction §1](../subtraction/README.md#1-subtract-eight-faces-with-eight-intersections) | The power-counting rule at $n\ge2$ |
| `G_lead`, `X_zeta3`, `U0`, `F`, `Z`, `P`, `H`, and every pole in the adjacent, exchange, streamed and matching tables | [tables.py](tables.py). Evaluated from Bernoulli numbers at all stored orders | every stored entry | **The closed formulas.** This tests the evaluation, normalisation and storage, not the derivation |
| `Xr` | Not recomputed. Read from [streamed.csv](../matching/streamed.csv), [sequence.csv](../matching/sequence.csv) and [exchange](../exchange/bare.txt) | each other | everything |

[audit.py](audit.py) is the only program that loads producer modules. It
passes their output to the modules above as arguments. A test inspects the
imports of those modules and allows only the standard library and this
directory.

The draft of this package was written by a reviewer of commit `3ae71f3`
who had read the producers. The independence is of code and method, not of
authorship or of the hypotheses below.

## Derivation

**Assume** the regulated Schwinger integral of [series](../series/README.md)
for one ABAB pairing, with its heat kernel, meromorphic continuation and
integration by parts, and the cuts that define the coefficients of the masters
in [crossed](../crossed/banana.md). Fix $n\ge2$ and work coefficientwise in $b$.

**Claim.** The four electron times $s_i$ and photon times $u,v$ of the
physical trace give the finite list of modes in ⟨1⟩1. Under the signed
moment rule they give $V(0)$ by ⟨1⟩2 and ⟨1⟩3. The signed data of the
ultraviolet faces are those of ⟨1⟩4.

### ⟨1⟩1. Modes from matrices

**⟨2⟩1.** Represent $\gamma_1,\ldots,\gamma_4$ on four states by permutations
with phases $i^k$. The generator $i(\gamma_1\gamma_2+\gamma_3\gamma_4)$
is diagonal there, so an electron line contributes a frequency in
$\{-2,0,2\}$ (`clifford`, `spin` in [Trace.lean](Trace.lean)). Trace each of the
ten partial Wick contractions by following the four states.

**⟨2⟩2.** Remove vertex 0 from the circuit. The conductances and the
phase $q=\pm1$ of the field give the matrix `form`. A contraction of edges
$i,j$ is $D_i^t\operatorname{adj}(M)D_j$. It is affine in each
conductance. Hence an electron factor $H=\coth$ becomes the
sign of its frequency, and the four corner values of the two photon
conductances determine all photon powers (`corners`).

**⟨2⟩3.** Multiply, collect equal exponents and divide by 16 per contraction.
Imaginary parts and half-integral frequencies must cancel, and the program
stops if they do not. QED.

### ⟨1⟩2. One radial variable

**⟨2⟩1.** Take $\delta$, $w$ and the signed radial variable $t$ from
[banana.md §4](../crossed/banana.md#4-uniformising-the-three-moments), with
$D=\delta^2,\ q=t^2$. The producer expands in a further variable $\eta$. Here
$D$ itself is used, and

$$
\cosh w=\frac{1+D(q-1)/2}{\sqrt{1-D}},\qquad
\frac{dr}{dt}=\frac{\delta}{2b}
\left[1+\frac D4\left(t-\frac1t\right)^2\right]^{-1/2}.
$$

The square of the first numerator minus $1-D$ is
$\frac D4[4q+D(q-1)^2]$, which gives the second formula
(`radial_polynomials` in [Moments.lean](Moments.lean)).

**⟨2⟩2.** The coefficient of $D^j$ in the inverse square root times
$q^h$ has moment

$$
\frac{(-1)^j\binom{2j}j}{16^j}\sum_{z=0}^{2j}(-1)^z\binom{2j}z M(z-j+h).
$$

Multiplication by $(t-1/t)^2$ is a second difference in $h$, which determines
these numbers (`jacobian_unique`). Negative arguments of $M$ are needed.
Without them the first correction already changes (`missing_negative`).

**⟨2⟩3.** An arc factor $y=e^{f\operatorname{artanh}s}(1-s^2)^{-\alpha}$ obeys
$(1-s^2)y'=(f+2\alpha s)y$. This recurrence has one solution (`arc_unique`).
Integrate its powers with the continued beta moments. QED.

### ⟨1⟩3. Residues

**⟨2⟩1.** With $b=2\operatorname{artanh}T$ one has

$$
[b^{r-1}]T^h=2^{1-r}[T^{r-1-h}]
\left(\frac{T}{\operatorname{artanh}T}\right)^r\frac1{1-T^2},
$$

also for negative $h$. Rank $k$ uses $r=2n-k$ and the weight $(r-1)!$.

**⟨2⟩2.** So three polynomials in $T^2$ with 53 coefficients each contain
all orders through $n=50$. No coefficient beyond index $n+2$
contributes at order $n$ (`window`, `residue_index`).

**⟨2⟩3.** Consecutive $r$ are related by differentiation, without division
(`derivative_step`, `integer_step`). [Replay.lean](Replay.lean) uses this to
evaluate all residues over the integers. Its theorem `sound` says what an
accepted list means. [replay.py](replay.py) inserts the three polynomials
and the **stored** column `B_lead`, and the Lean kernel accepts all 49
entries. It also refuses an altered entry, a shortened list, an altered
polynomial and an altered starting row. QED.

### ⟨1⟩4. Ultraviolet data

**⟨2⟩1. Parent trace.** Three electron edges are short and edge 3 is long.
For adjacent short contractions use
$\gamma_\mu\gamma_a\gamma_\mu=-(d-2)\gamma_a$ twice. This gives
$d(d-2)^2$, and $-(d-2)^3\gamma_b$ with a slash on the long edge. For
the crossed one sum over triples of indices. The two multipliers are
$-d(d^2-6d+4)$ and $(d-2)(d^2-10d+8)$ (`crossing`).

**⟨2⟩2. Spectators.** The long slash has four physical components with a
field-dependent frequency and $d-4$ without. Keep the factor $d-4$ until
after integration. Freezing $d=4$ agrees only at $d=4$ and is rejected.

**⟨2⟩3. Minors.** Evaluate the cofactors on the 64 corners of
the six conductances at phases $0,1,-1$ and take differences. The kernel
checks each of the seven polynomials as an identity in the conductances
(`minorU` to `minorY`, generated by [replay.py](replay.py)).

**⟨2⟩4. Census.** For a set of short times the margin is their number, minus
$2+k$ times the degree of the determinant, plus the degrees of $k$ minors.
If all four electron times are short, a field power $b^{2n}$ with $n\ge2$
supplies at least four more, which include the explicit phase powers. No
margin is negative for any of 63 sets and ten contractions. It vanishes for
exactly four triangles and four parents (`margins_hold`). QED.

### ⟨1⟩5. Why two different projections may be combined

The coefficient of the gamma quotient $G$ comes from momentum space and that of
$\mathcal B$ from proper time. They refer to one decomposition if
$1,G,\mathcal B$ are independent as functions of $\epsilon$ over $\mathbb Q(\epsilon)$.

**⟨2⟩1.** The banana has the positive representation

$$
\mathcal B(\epsilon)=\frac{\Gamma(1+3\epsilon)}{\Gamma(1+\epsilon)^3}
\int_{\sum s_i=1}U^{\epsilon-1}\,d^3s,\qquad
U=\sum_i\prod_{j\ne i}s_j .
$$

It is regular for $\epsilon>0$ and rational at positive integers.

**⟨2⟩2.** $G$ has a pole at every positive integer. A nonzero rational function
has finitely many zeros, so the coefficient of $G$ in a relation vanishes.

**⟨2⟩3.** At equal $s_i$ one has $U=1/16>1/27$. Since the gamma ratio at
$\epsilon=n$ is $(3n)!/n!^3\sim c\,27^n/n$, the function $\mathcal B$ grows
exponentially along the integers. It is not rational. QED.

Lean proves the conclusion (`independent` in [Masters.lean](Masters.lean))
with the poles, the values at integers and the growth as hypotheses. It
says nothing about the independence of numbers such as $\zeta(3)$ and
$\pi^2$. The same file bounds the order of every shifted term on the
two cuts (`mixed_bound`, `massive_bound`), and checks the
algebra of a dimension shift (`shift`) and of a translation on the two-mass
boundary (`translate`). The continued beta and Dirichlet integrals used there
are premises.

## What the mutations show

[checks.py](checks.py) requires failure in each of these cases:

- A mode is dropped, changes sign or has two frequencies exchanged. The gamma
  matrices commute across planes, the field is reversed, or one Wick term is
  missing.
- The moments lose their negative side, the sign of the rank or one shift.
  A mode of any rank changes. Input precision is too short.
- The contraction $02|13$ or the spectator slash is left out. An error is odd in
  the frequency, which a comparison of $|f|$ would miss.
- One sign in any minor changes.
- Any one stored number in the five tables changes, except the
  adjacent `Ar`. The same holds for gaps, blanks and unreduced fractions.

The table checks read the number of stored orders from the files. They
continue to apply when [streamed.csv](../matching/streamed.csv) grows
towards $n=50$.

## What is not checked

- **The finite rational parts.** `Xr` and the adjacent `Ar` are cross-read
  only. A change of `Xr` made consistently in all files passes, and a test
  records this. For $X_r$ use the [four-dimensional
  calculation](../crossed/bulk/README.md).
- **The mass matching.** `R0` enters as a stored input. Only
  $R=R_0+X_r/(128\cdot4^n)$ is tested, where $X_r$ is stored.
- **The mixed cut.** `G_lead` is tested against the closed formula of
  [crossed](../crossed/README.md), which is not derived again here.
- **The analytic hypotheses.** The heat kernel, the signed moments, the cuts
  and the continuation are common to both routes. An error there
  would not appear as a mismatch.
- **From Python to Lean.** The kernel starts from three integer polynomials and
  seven supports. That these represent the trace rests on the Python code and
  the argument above.
