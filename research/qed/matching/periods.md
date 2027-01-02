# One rational number per multiplicity

The difficulty of the crossed diagram is very uneven. Two poles follow
from the corners of its integration domain. Two scalar projections give
the entire coefficient of $\zeta(3)$. The only information needed
from its interior is **one rational number** at each order. Two different
integrations now supply it through 100 photons.

The [machine-readable table](sequence.csv) keeps that distinction visible.
Read $n$ as half the photon number. The physical observable, mass scheme
and stripped units are fixed in the [matching argument](README.md).
All 49 rows are complete.

| Field | Meaning |
| --- | --- |
| `U0,F` | Finite one-loop and on-shell two-loop coefficients |
| `Xd,Xs` | Predicted double and simple poles of one raw ABAB pairing |
| `Xr` | Computed rational finite part of the same pairing |
| `R0` | Rational contribution of the two adjacent pairings and mass insertions |
| `R` | Complete rational coefficient $R_0+X_r/(128\,4^n)$ |
| `Z,P,H` | Multipliers of $\zeta(3)$, $\pi^2$ and $\pi^2\log 2$ in $D_n$ |

The entries are exact fractions. The separation into these four terms
uses the basis produced by the integral calculation. It needs no
conjecture about linear independence of real numbers.

[streamed.csv](streamed.csv) stores the two ABAB poles and the rational
finite term obtained by [scaled integration](../exchange/simplex.md)
at $n=2$ to $50$. The [run record](streamed.md) gives revision, times and
digests.
The ζ(3) column is calculated separately from the cuts. At orders 2
through 8 [the direct computation](../exchange/bare.txt) also supplies
all four entries. The loader requires equality wherever both apply.

Every $X_r$ in this file now has a **second calculation**. An
[integral in exactly four dimensions](../crossed/bulk/README.md) with a
different regulator gives the same $X_r$ at all 49 orders. It uses no
three-loop master and no stream data. Its values were fixed before the
stream reached $n=41$, so rows $41$ to $49$ were a blind test. Both methods
share the [crossed trace](../series/kernel.py) and the two-loop jet $V_1$,
which has its own [independent check](../worldline/README.md). An error in
$V_1$ would move both by the same amount.

The other rational input is the adjacent finite part $A_r$ inside `R0`. A
[second integration](../adjacent/README.md#a-second-integration) covers it
through 22 photons. Its later rows have only a
[replay modulo one prime](../adjacent/README.md#a-second-calculation-of-the-rational-part)
of the same analytic formula.

## The cancellation

Put $p=4-4n$, $g=pU_0=B_{2n}/n$, $w=(128\,4^n)^{-1}$.
Let $v_n$ be the constant term of the crossed four-mass master
coefficient, the column `B_lead` of the [cut table](../crossed/coefficients.csv).
In the conventions above our result is

$$
\boxed{D_n=R_0+w X_r+
  \left[7w v_n-(n+\tfrac74)g\right]\zeta(3)
  +g\left[-\tfrac5{16}\pi^2+\tfrac12\pi^2\log 2\right].}
$$

**⟨1⟩1. Find the geometric pieces.** The
[adjacent trace](../adjacent/README.md) gives $32\,4^n$ multiplying
$\zeta(3)$ in one adjacent pairing. The
[mixed cut](../crossed/README.md) gives
$q_n=-8\,4^n-16(n+1)4^n g$. The
[four-mass projection](../crossed/banana.md) gives $v_n$. The crossed
coefficient is $8q_n+7v_n$ under the stated master expansions and pole
bounds. These inputs include the full spin trace and no diagram weights.

**⟨1⟩2. Sum the pairings.** The two adjacent terms contribute $64\,4^n$.
The mixed cut supplies $-64\,4^n$, so this geometric series disappears
coefficient by coefficient. The surviving crossed and adjacent sum,
multiplied by $w$, is $7wv_n-(n+1)g$.

**⟨1⟩3. Put the mass on shell.** Only the two-loop mass insertion adds
periods at this order in the stripped normalisation. Its contribution is
$g[-3\zeta(3)/4-5\pi^2/16+\pi^2\log 2/2]$. Adding this to ⟨1⟩2 proves
the displayed period terms. The remaining rational part is
$w(2A_r+X_r)+C_{0,r}$, with $C$ the mass correction in
[Matching.lean](Matching.lean). This proves the formula.
[Periods.lean](Periods.lean) checks `weight_cancel`, `geometric_cancel`,
`mass_periods` and `assemble` in any characteristic-zero field.

In formal series language, let $\theta=z\,d/dz$,
$\mathcal U=\sum_{n\ge2}U_0(n)z^n$, $\mathcal B=4(1-\theta)\mathcal U$,
and $\mathcal V=\sum_{n\ge2}v_n(z/4)^n$. The entire multiplier of
$\zeta(3)$ is $7\mathcal V/128-(\theta+7/4)\mathcal B$.
Each identity is coefficientwise, with no assertion of convergence.

## A separate test at the poles

For the Laurent series $U=U_0+\epsilon U_1+\cdots$ and
$V=V_{-1}/\epsilon+V_0+\cdots$ at one and two bare loops,
$V_{-1}=3g/4$ and $V_0=F+(p-3/2)U_0+3pU_1/4$. The two predictions
below use no three-loop finite input.

**⟨1⟩1.** Take the [local subtraction](../subtraction/README.md) as
the analytic hypothesis about the crossed singular part.
Extract its first two coefficients after removing $4^n$.
Substituting the two relations above gives

$$
 4^{-n} X_{-2}=24g,\qquad
 4^{-n} X_{-1}=64F+20g-48U_0+24pU_1 .
$$

**⟨1⟩2.** For either pole, the matching equation is
$w(2A_i+X_i)+C_i=0$. Substitute ⟨1⟩1 and the
[lower-loop prediction](predictions.md) for $-C_i$. Solve for $A_i$.

$$
\begin{aligned}
4^{-n} A_{-2} &=(18p-12)g,\\
4^{-n} A_{-1} &=(48p-32)F+(48p-151)g+24U_0+(18p-12)pU_1 .
\end{aligned}
$$

**⟨1⟩3.** Conversely these two equations and ⟨1⟩1 imply both pole
cancellations. The hypotheses constrain neither rational finite part.
See `local_poles`, `pole_iff` and `adjacent_iff` in [Periods.lean](Periods.lean).
The residue tests share the same lower-loop input. A successful test
does not by itself verify the finite mass scheme or the integral.

## Replay

Run `bash research/qed/check.sh --matching`. The Python loader enforces
the pinned order ranges, reduced fractions and projection relations.
It cross-checks each available raw pair with the other methods that
reach its order. [sequence.py](sequence.py) compares the resulting bytes
with [sequence.csv](sequence.csv) and emits closed rational propositions.
Lean checks those with `decide +kernel`, including the two residue tests,
the separated period coefficients and the finite rational assembly
at every order. The parser and statement generator remain in the
trust boundary. The kernel proves the propositions on the supplied data.
It does not establish that the data are the values of the integrals.

For example, `python3 -B research/qed/matching/match.py 8` prints the
sixteen-photon coefficient. Any pair count from 2 to 50 works. Beyond
$n=8$ the matching itself cannot detect a wrong $X_r$ with correct poles.
`test_finite_term` alters $X_r$ at every order. The earlier calculations
refuse the change through $n=6$. From there on the altered row still
matches with all poles cancelled, and only the comparison with the
four-dimensional value fails.
