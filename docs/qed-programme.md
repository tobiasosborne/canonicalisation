# Three-loop photon scattering at arbitrary multiplicity

**Current research phase. The [library](handoff.md) is stable and the first
target is computed through 100 photons, without a closed form.**
Find a closed-form generating function for low-energy photon amplitudes
at three loops in four-dimensional spinor QED with a massive electron.
The [current QED library](qed.md) supplies diagrams, signs, multiplicities
and checks. Renormalisation, integral reduction and evaluation take place in
the separate [analytic calculation](../research/qed/README.md).

This is the first major physics test of the [compiler vision](vision.md).
Can symmetry change which terms we have to construct in the first
place? The scientific goal is the generating function. The software
goal is a method another calculation can reuse.

## What would count as success?

Start with all photons of positive helicity in the all-outgoing convention.
Keep exactly one closed electron loop, the term linear in the number of
identical fermion species. In a constant self-dual field $F_+$, write the
corresponding one-particle-irreducible effective Lagrangian at loop order
$L$ as a formal weak-field series after removing the vacuum and Maxwell terms.

$$
z = \frac{e^2 F_{+\mu\nu} F_+^{\mu\nu}}{m_e^4},
\qquad
G_L(z) = \frac{\mathcal L^{(L)}(F_+)}{m_e^4}
= \sum_{n\ge 2} c_n^{(L)} z^n .
$$

The coefficient of $z^n$ gives the leading low-energy $N=2n$ photon
interaction in this sector. Retain the loop coupling factors in $c_n^{(L)}$.
**The first target is $G_3$.** Derive how to recover the amplitude with
labelled photons, including its polarisation tensor and normalisation.
The hundred-photon case is $c_{50}^{(3)}$. It is a milestone on the way
to a formula valid for every $n\ge 2$.

> **Status on 2 January 2027.** The [research sequence](../research/qed/matching/sequence.csv)
> gives $c_n^{(3)}$ exactly for $n=2$ to $50$, under the stated integral,
> regulator and on-shell hypotheses. No formula or recurrence is proved
> for every $n$.

A full result would cover the other helicities and fermion-loop sectors
and include the contributions required to pass from local vertices to
connected scattering. For example, [reducible contributions](https://arxiv.org/abs/1807.10697)
already enter the two-loop low-energy amplitudes from six photons onwards.
State the sector of every published coefficient.

## How to get there

### 1. Recover two independent four-photon coefficients

Start in a general background so the two invariants remain independent.
Use the physical electron mass and the charge measured at zero momentum.
In the following convention, reproduce the [known two-loop corrections](https://arxiv.org/pdf/hep-ph/9708449#page=3)
from the calculation.

$$
\mathcal L_{F^4}^{(1)}+\mathcal L_{F^4}^{(2)}
= \frac{\alpha^2}{90 m_e^4}\left[
\left(1+\frac{40}{9}\frac{\alpha}{\pi}\right)(F_{\mu\nu}F^{\mu\nu})^2
+\frac{7}{4}\left(1+\frac{1315}{252}\frac{\alpha}{\pi}\right)
(F_{\mu\nu}\widetilde F^{\mu\nu})^2\right].
$$

Show cancellation of regulator poles and gauge dependence. Check that
replacing a photon polarisation by its momentum gives zero. Then specialise
to the self-dual field and compare a sequence of coefficients against the
[one- and two-loop formulas](https://arxiv.org/abs/hep-th/0205004).
This second test checks how the method scales with photon number.

### 2. Derive and check the first three-loop coefficients

Two internal photon lines join four points on the electron loop. Their
endpoints can alternate or occur in adjacent pairs. Use the background
field to sum external insertions on these two skeletons. At small $N$,
check the expansion against explicit labelled diagrams. Select the
sector with `--one-cycle`, or with `diagram.cycles.len() == 1` in the
[Rust stream](../src/qed.rs). The CLI option `--quenched` would discard
the entire sector. The [circle enumerator](qed.md#generate-one-electron-circle-directly)
lists the same skeletons directly. Lean [proves](proofs/qed-chords.md)
that one third of the two-chord circles alternate and two thirds are
adjacent, for every positive number of external photons. These are counts
of diagrams. No integral has been evaluated.

The proposed calculation uses dimensional regularisation with
$d=4-2\epsilon$ for internal momenta and four-dimensional external
polarisations. Keep terms that can multiply poles before taking the limit.
Track [subdivergences and their forests](https://arxiv.org/abs/1711.06121)
with their embeddings and multiplicities. Test whether equivalent marked
forests can share a counterterm calculation using the library's
[transport and coefficient rules](proofs/coefficients.md).
Check mass insertions independently by expanding the lower-loop actions
in the bare mass. A [finite mass shift](https://arxiv.org/abs/hep-th/9907190)
can change the large-order behaviour even when the poles cancel.

Keep local terms separate from infrared propagation when matching to
the [low-energy amplitude](https://arxiv.org/abs/2604.00099). Compare the
first three-loop coefficients with an independent evaluation, for example
a worldline calculation or a numerical integral with stated uncertainties.

### 3. Turn the sequence into a generating function

Canonicalise momentum routings, masses, propagator powers and numerators.
Use integration by parts to express the single-scale vacuum integrals in
a basis of master integrals. Record linear identities separately from
invertible changes of variables. The [existing linear checker](linear.md)
works over the rationals. A reduction with coefficients depending on $d$
needs its own justification.

Look for a recurrence in $n$ with proved initial conditions and a
derivation valid at every step. [Finiteness of the master basis](https://arxiv.org/abs/1004.4199)
leaves the cost of reduction and the existence of a compact recurrence
open. A recurrence proved for all $n$ would be a useful result in its
own right. Distinguish it from a fit to a table and from a closed form.

Compute through $N=100$ if feasible. With the on-shell conventions above,
test the [conjectured large-multiplicity behaviour](https://arxiv.org/abs/hep-th/0409021)

$$
\frac{c_n^{(3)}}{c_n^{(1)}} \;\longrightarrow\;
\frac{(\alpha\pi)^2}{2}
\qquad (n\to\infty).
$$

Report finite-order evidence and its uncertainty separately from any
proof of the limit. Check current literature before claiming novelty.

> **Status on 2 January 2027.** The prediction above is the one we set out
> to test. The ratio is computed through $N=100$ in this sector, which has one
> electron loop and only one-particle-irreducible, all-plus contributions.
> The corresponding two-loop ratio tends to $\alpha\pi$, as expected.
> At three loops the ratio reaches $0.47197\,(\alpha\pi)^2$ at $N=100$.
> [Two extrapolations](../research/qed/growth/README.md)
> give $0.487334852\,(\alpha\pi)^2$, which agrees with
> $(\alpha\pi)^2/2-\alpha^2/8$ and not with $(\alpha\pi)^2/2$.
> Both assume an expansion in powers of $1/n$ that we have not proved.
> **The open question** is whether this is the true limit and, if so, where
> the extra term comes from. The electron's anomalous moment would explain
> it, but that argument is a heuristic. The coefficients have no
> confirmation from outside this project.

## Evidence to publish

Show where the savings arise. At small photon numbers compare explicit
labelled diagrams with the background-field route for the same coefficient.
Count the distinct terms, subtraction forests and integrals actually
constructed at each stage. Separate the savings due to the choice of
physical representation from the savings due to canonicalisation.

For each reusable reduction, give its hypotheses and show what happens
when one fails. For instance, a change of loop momentum may preserve the
denominators while transforming the numerator. The transported numerator
and the marked subtraction data must accompany any reuse. Try the same
rule on a second family and report which parts depend on QED.

Follow the [project proof standard](../CONTRIBUTING.md#mathematical-changes).
Pair each consequential result and algorithm with a Lamport-style
argument and a named Lean theorem. State any analytic assumptions still
needed for integral identities or master values. Replay a reduction from
the original input and reject a corrupted coefficient or multiplicity.
Publish the conventions, inputs, independent checks and measurements for
the complete calculation, including the cost of checking it.
