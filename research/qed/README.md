# Can we compute the interaction without listing the photons?

A weak, slowly varying electromagnetic field lets us ask for a different
number of external photons by changing the power of a single variable.
At three loops with one electron circle, the two internal photons give
just two chord patterns. The hard part is evaluating the two patterns
with their spin factors and subtractions intact.

This is the analytic branch of the [QED programme](../../docs/qed-programme.md).
It runs independently of the library release. All results below are
**research calculations**. The integrals, regulator and on-shell
identities have explicit hypotheses. There is no claim of priority or
of a complete formal derivation of QED.

## What we computed

Select the term linear in the number of identical massive electron
species, in the local one-particle-irreducible effective Lagrangian.
Take all external photons of positive helicity in the all-outgoing
convention at leading order in their momenta. With physical mass $m$,
Thomson charge $e$, $a=\alpha/\pi$ and $z=e^2 F_+\cdot F_+/m^4$,
write the three-loop term as

$$
\frac{\mathcal L^{(3)}(F_+)}{m^4}
\sim -\frac{a^2}{8\pi^2} \sum_{n\ge2} D_n z^n .
$$

The series is formal. The coefficient in the [original notation](../../docs/qed-programme.md)
is $c_n^{(3)}=-a^2D_n/(8\pi^2)$. The entries below give the four terms
of $D_n=r+s\zeta(3)+t\pi^2+u\pi^2\log 2$.

| Photons | $r$ | $s$ | $t$ | $u$ | Bare integral check |
| ---: | ---: | ---: | ---: | ---: | --- |
| 4 | $2209/122880$ | $3727/81920$ | $1/192$ | $-1/120$ | Momentum and position space |
| 6 | $272707/20643840$ | $-30509/917504$ | $-5/2016$ | $1/252$ | Momentum and position space |
| 8 | $-10583339089/317089382400$ | $31480259/671088640$ | $1/384$ | $-1/240$ | Momentum and position space |
| 10 | $429455735143/4650644275200$ | $-629164579/5905580032$ | $-5/1056$ | $1/132$ | Two position-space reductions for X |
| 12 | $-4999302981873437/14773828504780800$ | $11074367664103/31267361914880$ | $691/52416$ | $-691/32760$ | Two position-space reductions for X |
| 14 | $85252995186870793/52003876336828416$ | $-891195333119/549755813888$ | $-5/96$ | $1/12$ | Fixed dimensions and separate crossed period projection |
| 16 | $-1326424608164327453036147/129326211324501295104000$ | $3742668261104954171/382805968326492160$ | $3617/13056$ | $-3617/8160$ | Fixed dimensions and separate crossed period projection |

For four, six and eight photons the momentum and position-space calculations
agree on **every rational function of the regulator** multiplying the three
masters. The [comparison](matching/bridge.md) works on each chord pattern
separately. The [predictions](matching/predictions.md) from lower loops
predate the integrated results. A pole test alone can miss an incorrect
finite part.

The [adjacent calculation](adjacent/README.md) now gives a complete
[bare table](adjacent/bare.txt) for one pairing through 100 photons.
For the crossed diagram X the [fixed-dimension method](exchange/README.md)
and [direct moments](series/README.md) agree through twelve photons.
These two calculations share the heat kernel and scalar identities.
The [mixed-master formula](crossed/README.md) and
[four-mass projection](crossed/banana.md) give the entire coefficient
of ζ(3). At fourteen and sixteen photons this prediction agreed with
the blind fixed-dimension calculation. The [local subtraction](subtraction/README.md)
also predicts both poles of X before any finite integration.

The [combined sequence](matching/sequence.csv) contains complete candidate
results **through 100 photons**, one row for each even photon number from 4.
The [scaled simplex method](exchange/simplex.md) supplies the
[rational crossed input](matching/streamed.csv), which is
[one rational number](matching/periods.md) per order.
A [separate integral in four dimensions](crossed/bulk/README.md)
reproduces this number at all 49 orders. For 82 to 98 photons its values
were fixed [before the others were computed](matching/streamed.md).
The two integrations start from the same [spin trace](series/kernel.py)
in the heat kernel and the same finite two-loop term. The
[worldline route](worldline/README.md) checks the second separately. A
[second derivation](independent/README.md) of the crossed trace and of the
four-mass projection agrees at all 49 orders. The adjacent finite part has
a [second integration](adjacent/README.md#a-second-integration) through
22 photons only. Beyond that its rows are
[recomputed modulo one prime](adjacent/README.md#a-second-calculation-of-the-rational-part)
from the same analytic formula. The [loop ratios](growth/README.md) include rational bounds
for the numerical error in evaluating the periods. At two loops the ratio
tends to the conjectured value. If the three-loop ratio has an expansion
in $1/n$, the 49 rows place its limit for this sector at
$\frac12-\frac1{8\pi^2}$ in units of $(\alpha\pi)^2$ and not at the
conjectured $\frac12$. This is numerical evidence with a heuristic
explanation. The expansion is unproved and the coefficients have no
outside confirmation.

At four photons, a [sum over the 630 ordinary labelled diagrams](labelled/README.md)
recovers both all-plus master triples before expanding the regulator.
Switching two helicities gives a separate mixed projection. Together they
determine both quartic operators in this sector. A [third projection](labelled/README.md#a-third-projection-at-right-angles),
with four equal linear polarisations at right angles, satisfies the equation
that two operators impose on it. It shares the diagram list, trace
recursion and reduction with the mixed sum. A [constant magnetic field](labelled/README.md#a-check-without-labelled-diagrams)
gives the mixed sum again with no labelled diagrams. That route shares only
the scalar reduction and the master values.

The [labelled vertex rule](selfdual/README.md)
restores the polarisation tensor and Fourier phase. It includes a
quadratic algorithm for the sum over perfect matchings of spinors.
Additional electron loops, reducible propagation and finite-energy
corrections lie outside this observable.

## Reproduce the calculation

Use Python 3.10+ and the [pinned Lean toolchain](../../lean/lean-toolchain)
through elan. The [streaming scalar integration](tables/README.md)
also uses a C++17 compiler and GMP with its C++ headers. Matching alone
requires neither. The Rust library build stays independent.

```bash
python3 -B research/qed/matching/match.py 2
python3 -B research/qed/matching/match.py 50
bash research/qed/check.sh --matching
bash research/qed/check.sh --quick
bash research/qed/check.sh --full
bash research/qed/check.sh --extended
```

The first command matches four photons using stored bare inputs.
The second prints the 100-photon coefficient. Any pair count from 2
through 50 gives a complete row.
Choose one verification level.

- `--matching` checks the saved data, the exact change of basis, all
  49 lower-loop and period projections, the 49 complete rows and the mass
  algebra. It compares the saved crossed rational parts with the
  four-dimensional values.
- `--quick` runs the focused checks for the individual methods as well,
  including the [second derivation](independent/README.md) of the projections,
  the [compiled Lean reduction checker](ibpcert/README.md) at four photons
  and the [loop ratios](growth/README.md) with both extrapolations.
- `--full` also regenerates the four- and six-photon momentum inputs
  and both reductions, position-space moments through eight photons,
  fixed-dimension exchange through twelve and adjacent through 100.
  One adjacent row, at 14 photons, is integrated again in position space.
  It regenerates and checks the four-photon labelled inputs for both
  helicity projections and the right-angle one.
  It integrates the crossed diagram again in four dimensions, through
  100 photons by one method and eight by another. Two expansions of the
  first integrand are compared in every channel through 16 photons.
- `--extended` adds eight-photon momentum regeneration and both
  reductions plus direct position-space moments through twelve photons,
  fixed-dimension exchange through sixteen and the scalar tables through
  degree 204. The second four-dimensional method continues to ten photons
  and the comparison of expansions to 24.

On the laptop of the [run record](matching/streamed.md) the last three levels
took about 4, 12 and 30 minutes, with other jobs running.

**No level repeats the stream at every order.** Apart from `--matching`
they all generate the rows through 16 photons. To generate all 49 and
compare each with the stored one, allow
[about 75 minutes](matching/streamed.md) for

```bash
bash research/qed/exchange/stream.sh
```

This passed at `089bd2b` on 2 January 2027.

`bash research/qed/exchange/check.sh --hundred` integrates just the
100-photon row again in about six minutes, with both channels from the stream.

The [integration record](integration.md) lists recently recovered results,
the commands that check them and what each leaves open.

## Follow one coefficient

1. **Identify the diagrams.** [Marked forests](forests/README.md) keep
   each embedding, its electron flow and allowed subtractions. They show
   under which Ward and locality assumptions whole families reduce to
   mass derivatives. A four-photon test accounts for 1,926 forest terms.
2. **Control the regulator.** The [two-plane calculation](twoloop/README.md)
   derives the independent quartic shifts $40/9$ and $1315/252$ and the
   lower-loop Laurent coefficients needed for matching. The
   [worldline route](worldline/README.md) independently reproduces even
   the terms that vanish as the regulator goes to zero. A separate
   [self-dual computation](selfdual/README.md) checks the finite
   coefficients through [100 photons](selfdual/coefficients.csv).
3. **Compare the first three orders.** The [momentum expansion](background/README.md)
   feeds [three vacuum masters](masters/README.md). Independently, the
   [position-space kernel](series/README.md) integrates a series of
   Schwinger-parameter moments. Both retain $d-4$ spectator dimensions.
   The [Lean replay](ibpcert/README.md) checks the reduction of all
   101,862 momentum terms. Its general theorems are kernel-checked.
   A compiled checker evaluates the full inputs.
4. **Take the finite limit.** [Mass matching](matching/README.md)
   explains every prefactor and what is verified by
   [Matching.lean](matching/Matching.lean) and [OnShell.lean](matching/OnShell.lean).
   The proofs are conditional on the supplied integral evaluations.
   [The mutation tests](matching/checks.py) include a wrong finite term
   that leaves every pole unchanged.

The remaining goal is a tractable integrated generating function for
arbitrary $n$. An all-order integrand, a table at fixed proper times and
an integrated on-shell coefficient are different milestones.
