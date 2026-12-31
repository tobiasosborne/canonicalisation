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
| 8 | $-10583339089/317089382400$ | $31480259/671088640$ | $1/384$ | $-1/240$ | Position space only |

For the four- and six-photon entries the two approaches agree on each
chord pattern separately, including the double pole, simple pole, rational
finite part and $\zeta(3)$ term. The [predictions](matching/predictions.md)
from lower loops predate the integrated results. A pole test alone can
miss an incorrect finite part.

The [labelled vertex rule](selfdual/README.md#15-extract-an-outgoing-labelled-vertex)
restores the polarisation tensor and Fourier phase. It includes a
quadratic algorithm for the sum over perfect matchings of spinors.
Additional electron loops, other helicities, reducible propagation and
finite-energy corrections lie outside this observable.

## Reproduce the calculation

Use Python 3.10+ and the [pinned Lean toolchain](../../lean/lean-toolchain)
through elan. No new Rust dependency or change to the library build is
needed. From the repository root run

```bash
python3 -B research/qed/matching/match.py 2
bash research/qed/check.sh --matching
bash research/qed/check.sh --full
```

The first command matches four photons using stored bare inputs. Use
`3` or `4` for six or eight. The second runs the on-shell Lean proofs
and checks both the saved data and all 49 lower-loop controls. The full
run additionally invokes each programme's own checks, recomputes the
dimension-dependent reductions, replays the original terms through an
independent sequence of identities and regenerates the first three
position-space answers. Allow time for exact rational arithmetic.

## Follow one coefficient

1. **Identify the diagrams.** [Marked forests](forests/README.md) keep
   each embedding, its electron flow and allowed subtractions. They show
   under which Ward and locality assumptions whole families reduce to
   mass derivatives. A four-photon test accounts for 1,926 forest terms.
2. **Control the regulator.** The [two-plane calculation](twoloop/README.md)
   derives the independent quartic shifts $40/9$ and $1315/252$ and the
   lower-loop Laurent coefficients needed for matching. A separate
   [self-dual computation](selfdual/README.md) checks the finite
   coefficients through [100 photons](selfdual/coefficients.csv).
3. **Compute each bare integral twice.** The [momentum expansion](background/README.md)
   feeds [three vacuum masters](masters/README.md). Independently, the
   [position-space kernel](series/README.md) integrates a series of
   Schwinger-parameter moments. Both retain $d-4$ spectator dimensions.
4. **Take the finite limit.** [Mass matching](matching/README.md)
   explains every prefactor and what is verified by
   [Matching.lean](matching/Matching.lean) and [OnShell.lean](matching/OnShell.lean).
   The proofs are conditional on the supplied integral evaluations.
   [The mutation tests](matching/checks.py) include a wrong finite term
   that leaves every pole unchanged.

The remaining goal is a tractable integrated generating function for
arbitrary $n$. An all-order integrand, a table at fixed proper times and
an integrated on-shell coefficient are different milestones.
