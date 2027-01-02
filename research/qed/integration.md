# What came out of the interrupted work

Several strands of the analytic QED calculation stopped mid-way at the end
of December 2026. This record says what became of each one: where the
result lives, how to check it and what it leaves open. Add a row when a
strand is settled, including when the answer is to drop it.

| Result | Canonical home | Evidence and commands | Limitations | Disposition |
| --- | --- | --- | --- | --- |
| A four-dimensional calculation of the crossed finite coefficient $X_r$ for $n=2$ to $50$ (100 photons) | [crossed/bulk](crossed/bulk/README.md), values in [coefficients.csv](crossed/bulk/coefficients.csv) | `bash research/qed/crossed/check.sh` compares with the stream at all 49 orders. `--full` integrates all 49 rows again. | Exact agreement at finitely many orders, with no theorem for all $n$. Both routes read the crossed trace (heat kernel, Wick contractions and spin) from [kernel.py](series/kernel.py) and use the same two-loop jet $V_1$. Details below. | Merged from `ed1653a`, then audited and extended. |
| A right-angle projection that tests the ++−− coefficient at four photons, on every master in $\mathbb Q(d)$ | [labelled](labelled/README.md#a-third-projection-at-right-angles), claim in [normal.first.json](labelled/inputs/normal.first.json) | `bash research/qed/labelled/check.sh --quick` checks the saved claim, the lower loops and altered inputs. `check.sh --emit DIR` recomputes it, `certify.sh DIR --normal` replays the reduction in compiled Lean. | Shares the diagram list, trace recursion, tensor solver and reduction with the mixed sum. A common factor in all labelled sums is invisible to it. The next row fixes that factor. | Merged from `5de3489`, then audited and extended. |
| A rank-two background that gives the ++−− coefficient without labelled diagrams, on every master in $\mathbb Q(d)$ | [background](background/README.md#a-magnetic-field-of-rank-two) for the field, [labelled](labelled/README.md#a-check-without-labelled-diagrams) for the comparison, claim in [plane.first.json](masters/plane.first.json) | `bash research/qed/background/check.sh` tests the integrand, `bash research/qed/masters/check.sh` regenerates and replays the claim, `bash research/qed/ibpcert/check.sh 2` replays it in compiled Lean, `python3 -B research/qed/labelled/probes.py` compares five probes. All are part of `--quick`. | Shares the scalar reduction and master values with the labelled sums, and the generator with the self-dual background. Four photons only. | Merged from `d6ae3ec`, then completed. |
| A second derivation of the crossed projections: 232 trace modes, `B_lead` for $n=2$ to $50$, the parent traces, the minors and the ultraviolet census | [independent](independent/README.md) | `bash research/qed/independent/check.sh` (15 seconds) compares with the producers and all five stored tables, replays the 49 residues in the Lean kernel and runs the mutations. Part of `--quick`. | Shares the heat kernel, the signed moment rule and the cuts with the producers. Does not recompute `Xr`, `Ar`, `R0` or the derivation of `G_lead`. | Merged from `9b6c14d`, then completed. |
| The crossed rational input and the complete on-shell sequence for $n=2$ to $50$ (100 photons) | [streamed.csv](matching/streamed.csv) with its [run record](matching/streamed.md), [sequence.csv](matching/sequence.csv) | `bash research/qed/check.sh --matching` rebuilds all 49 rows, compares $X_r$ with the four-dimensional values and replays the assembly in Lean. `bash research/qed/exchange/check.sh --hundred` integrates the last row again (six minutes). | Exact results at 49 orders under the stated integral, regulator and on-shell hypotheses. Both routes to $X_r$ use the two-loop jet $V_1$ and the heat kernel. No standard level repeats rows 9 to 50 of the stream. `bash research/qed/exchange/stream.sh` repeats all 49. It passed at `089bd2b` (69 minutes). | Rows 35 to 50 adopted from a clean run at `8f259f3`. The older sweep at `6bb91bd` is superseded. [hundred.txt](exchange/hundred.txt) and [hundred.parts](exchange/hundred.parts) are kept as the record by rank. |
| Loop ratios through 100 photons, and their extrapolation | [growth](growth/README.md), values in [ratios.csv](growth/ratios.csv) | `bash research/qed/growth/check.sh`, part of `--quick`. It includes a [recomputation](growth/audit.py) that shares no code with the first. | Rigorous enclosures of 49 ratios. The two-loop limit is proved on paper. The three-loop limit is an extrapolation. The anomalous-moment argument is a heuristic. | Extended from 68 photons, then audited. |
| A replay of all scalar moments through degree 204, 40,794,180 public rows | [tables](tables/README.md#degree-204-replay), raw output in [replay.txt](tables/replay.txt) | `bash research/qed/tables/check.sh --full` (89 seconds). Part of `--extended`. | Modular and low-index comparisons. No certificate for each row. | Merged from `9b45b16`, which cited a file that was never saved. Its numbers now come from a completed run at `8f259f3`. |
| A kernel enumeration of the ultraviolet faces of the crossed diagram, and the integer scale that clears its photon endpoints | [exchange](exchange/README.md#2-regulator-matching), [simplex.md](exchange/simplex.md#3-photon-endpoints) | `bash research/qed/exchange/check.sh` checks [Faces.lean](exchange/Faces.lean) on all 64 sets of shrinking edges and compares its support formulas with the signed minors. Part of `--quick`. | The support formulas are inputs to the Lean proof. The passage from exponents to convergent sectors remains a paper argument. | Merged from `fa7e946`, then repaired and audited. |
| A bridge from the library's labelled diagrams to the four-photon sum | `bridge/qed` at the top of the repository, on `main` only. The calculation it calls is [labelled](labelled/README.md) | `bash bridge/qed/check.sh` matches all 630 diagrams, takes representatives, stabilisers and weights from the library and recovers both stored claims over $\mathbb Q(d)$. `--full` also evaluates all 630 in both frames and finds one value per class. | Shares the integrand, tensor average and reduction with the labelled sums, so it tests the diagram list, the classes and the weights only. The list and classes of [diagrams.py](labelled/diagrams.py) remain the independent comparison. Not part of any check here. | New on 2 January 2027. |

## The four-dimensional crossed calculation

**Recovered.** The draft `ed1653a` held the accelerated evaluator, 49 rows
and the algebra in [Bulk.lean](crossed/bulk/Bulk.lean), with no record of a
check. All rows were reproduced exactly.

**Changed in the audit.**

- The accelerated moments used to read selected channels of a scalar
  result and ignore the rest. They now refuse a dropped $\log 2$,
  harmonic cutoff or extra pole. No row changed.
- The derivation is written out, including the negative powers of the
  centre variable and the order of summation and continuation.
- The two evaluators are compared in every channel through 24 photons in
  the extended checks. The older [odds-ratio integral](subtraction/bulk.md)
  is now compared with the same table, through ten photons.
- [compare.py](crossed/bulk/compare.py) is the one comparison with the
  stream. Its tests alter inputs that it must reject.

**A limit found in the audit.** An error $\delta$ in the finite two-loop jet
$V_1$ shifts both routes by $64\cdot4^n\delta$. Their agreement cannot
detect it. The [worldline calculation](worldline/README.md) checks $V_1$
separately at all 49 orders.

**Open.**

- The identification of the integral with the Python sums is a paper
  argument with tests. Lean checks only the algebra.
- Cancellation of the nonphysical periods is verified order by order.
  A proof for all $n$ would have to replace those checks.

## The mixed-helicity projection

**Recovered.** The draft `5de3489` computed the labelled sum for four
equal polarisations normal to a 90° scattering plane. Its stored scalar
input was reproduced byte for byte by a fresh run.

**Changed in the audit.**

- The equation $N=\frac32P+3M$ was a pair of constants in the script. It
  is now derived from the two quartic invariants. [probes.py](labelled/probes.py)
  computes the coefficients from the momenta and polarisations.
- The claim and the digest of its input are stored. The checks reject a
  changed master, a wrong sign in one channel, a missing matching, the
  Euclidean sign of $Y^2$ and the symmetry group of the wrong frame.
- The three-loop sum runs in several processes. The result is unchanged.

## The rank-two background

**Recovered.** The draft `d6ae3ec` let the generator accept a field of
rank two but had no public option, checks or documentation. The default
self-dual input is unchanged byte for byte.

**Added.**

- `--rank 2` in [generate.py](background/generate.py). The reduced claim and the digest
  of its input are stored. The input is regenerated in every check.
- The derivation for one plane, with its heat kernel, spin factor and moments
  in [Background.lean](background/Background.lean).
- Comparison with the direct inverse at a point in $d=6$ and averaged over
  all planes in $d=4$. The two-loop value $-8/81$ tests the absolute
  normalisation.
- Two rows in [probes.py](labelled/probes.py). Mutations confuse the rank with
  $\operatorname{tr}1=4$, exchange the channel weights, drop the root factor
  and multiply all labelled sums by a common factor. All are rejected.

**Open.**

- At six and eight photons the magnetic field measures a different
  combination of invariants. No labelled sum is available there to
  compare with.
- The agreement is exact at four photons. That the constant field and the
  low-energy amplitude give the same quartic is a hypothesis.

## The independent review of the projections

**Recovered.** The draft `9b6c14d` came from a review of `3ae71f3`. It
held four Python libraries and four Lean files, with no program that used
them. One Lean proof did not compile. Once run, every reconstruction
agreed with the stored values. No stored number changed.

**Added.**

- [audit.py](independent/audit.py), which passes producer output to the
  reconstructions, and [checks.py](independent/checks.py) with the mutations.
- The repaired `coeff_congr` in [Replay.lean](independent/Replay.lean), with its
  statement unchanged, and [replay.py](independent/replay.py), which states the
  49 residues, seven minors and the census as closed theorems.
- A test that the reconstructions import no producer.

**Open.**

- The signed moment rule of [banana.md](crossed/banana.md) is common to both
  evaluations of `B_lead`. A direct integration checks the complete $\zeta(3)$
  coefficient only through 16 photons.
- `R0` beyond the orders in the [matching](matching/README.md) table and the
  derivation of `G_lead` have no second route in this package.
- The bounds on pole orders in [Masters.lean](independent/Masters.lean) take the
  continued beta and Dirichlet integrals as premises.

## The sequence through 100 photons

**Recovered.** An interrupted sweep at `6bb91bd` had left raw rows through
$n=40$ outside the repository. They served as a comparison only. All rows
were computed again in one pass and [checked](matching/streamed.md) before
any was stored. No row disagreed with any check, including the nine whose
values had been predicted blind.

**Changed.**

- The `--partial` option and the blank entries of the sequence are gone,
  since no order is incomplete. A missing row is now an error everywhere.
- The matching checks alter every $X_r$ and show that the poles do not notice.
  Only the four-dimensional value refuses the altered row.
- [ratios.py](growth/ratios.py) can remove powers of $1/n$ from the last rows.

**A surprise, audited.** If the three-loop ratio has an expansion in
$1/n$, the rows place its limit at $(\alpha\pi)^2/2-\alpha^2/8$ and not at
$(\alpha\pi)^2/2$, the value quoted in the [programme](../../docs/qed-programme.md).
Removing eight powers of $1/n$ leaves $4\cdot10^{-11}$ in units of $(\alpha\pi)^2$.
A separate program with a rational extrapolation leaves about $10^{-15}$.
At two loops, where the limit follows from a closed formula, both
methods leave distances of the same size. The expansion at three loops
is an assumption. The [growth page](growth/README.md#what-the-rows-say-about-the-limit)
gives the numbers and the comparison with nearby closed forms. A moment
$\alpha/2\pi$ of the electron would explain the difference.

**Open.**

- The large-order behaviour at three loops has no proof, and the literature
  has not been searched systematically for the extra term.
- Nobody outside this project has confirmed the three-loop coefficients.
- The adjacent finite part $A_r$ enters every row as well. A [second
  integration](adjacent/README.md#a-second-integration) covers it through
  22 photons. The closing review extended it from 12. The other rows have a
  [modular replay](adjacent/README.md#a-second-calculation-of-the-rational-part)
  that shares the analytic pair formula and works modulo one prime.
- An error in $V_1$ or the crossed trace would move both values of $X_r$. The
  [worldline route](worldline/README.md) checks $V_1$ at all 49 orders. The
  [momentum calculation](background/README.md) avoids the kernel through
  eight photons only.

## The ultraviolet faces

**Recovered.** The draft `fa7e946` had not been run. Both Lean files
compiled. Its new test failed on a missing import and passed once that was
added. No statement or formula changed.

**Added.**

- The test now also exchanges the two photons and drops one spanning tree
  from the supports. Both changes disagree with the signed minors.
- Altered copies of [Faces.lean](exchange/Faces.lean) without the gain of
  four field powers, with the wrong closing photon, without a marginal
  triangle, with a wrong pentad degree and with a phase term of leading
  order were all refused by Lean. This was a manual test.

## The levels after the recovery

On 2 January 2027 the top-level levels were run from clean exports of the
committed tree, on the machine of the [stream record](matching/streamed.md).

| Command | Revision | Result | Time |
| --- | --- | --- | ---: |
| `bash research/qed/check.sh --quick` | `1fae446`, `553217d` | Passed | 4 minutes |
| `bash research/qed/check.sh --full` | `b9fd310` | Passed | 12 minutes |
| `bash research/qed/check.sh --extended` | `1fae446` | Passed | 30 minutes |
| `bash research/qed/exchange/stream.sh`, all 49 rows | `089bd2b` | Equal to the stored rows | 69 minutes |
| `bash research/qed/adjacent/check.sh --full` | `c707d6f` | Passed | 3 minutes |

Other jobs ran at the same time. `1fae446` adds the second extrapolation
and `stream.sh` to `b9fd310`. `553217d` makes three tests stricter
and `c707d6f` adds the position-space check of the adjacent part. Every
other commit since changes only text.

## Code committed in the middle of a check

Two strands were not among the six drafts. Their code was committed on
31 December, minutes before the work stopped, while checks were still
running.

| Result | Canonical home | Where it is checked | Limitations |
| --- | --- | --- | --- |
| The odds-ratio integral of the crossed bulk (`328f1f9`) | [subtraction](subtraction/bulk.md) | `bash research/qed/subtraction/check.sh` at every level from `--quick`. Through 8 photons in `--full` and 10 in `--extended`, compared with the four-dimensional table. | Four orders at most. It shares the heat kernel with the four-dimensional table. |
| The scalar stream, its valuation bounds and the replay in another dimension (`7c51063`, `8b98d0d`) | [tables](tables/README.md) | `bash research/qed/tables/check.sh` in `--quick` and `--full` through degree 12. Degree 204 in `--extended`. | As for the degree-204 row above. |

## What was left in the scratch directory

The original checkout kept unpublished output in `target/qed-scratch`.
It is untouched, and no published result depends on it.

| Output | Disposition |
| --- | --- |
| A sweep of the crossed rows in three parallel lanes at `6bb91bd`, complete through $n=40$ | **Superseded** by the single pass recorded in [streamed.md](matching/streamed.md). Rows 35 to 40 served as a comparison and agree. The files for 41 to 43 are empty. |
| A reduced magnetic input and claim at four photons | **Superseded** by `generate.py --rank 2` and [plane.first.json](masters/plane.first.json), which are regenerated in every quick check. The saved claim is equal to the public one. |
| Notes and scripts of the projection review | **Superseded** by [independent](independent/README.md). |
| Logs, compiled Lean files and trial scripts, including cut integrals in `contours` | **Not adopted.** Never documented as results. We did not review the cut scripts. |

[hundred.txt](exchange/hundred.txt) and [hundred.parts](exchange/hundred.parts)
were already public at `8f259f3`. They record the 100-photon row by Wick
rank. Every quick check reassembles them and compares the row with
[streamed.csv](matching/streamed.csv). `bash research/qed/exchange/check.sh --hundred`
integrates them again. This passed on 2 January 2027 in under six minutes, and
once more at `089bd2b` in seven minutes beside two other jobs.

## Still unfinished

- A generating function for all $n$ at three loops. We have 49 exact
  orders and no recurrence proved for every $n$.
- For all $n$, the cancellation of the nonphysical periods, the agreement
  of the two crossed integrations and the large-order limit.
- A second route to $X_r$ beyond eight photons that avoids both the heat kernel
  and $V_1$. The [worldline route](worldline/README.md) covers $V_1$ alone.
- A second derivation of $X_r$, $A_r$ and $R_0$ in the
  [independent](independent/README.md) package, which only cross-reads them.
- A second integration of $A_r$ beyond 22 photons. Unlike $X_r$ it has none.
- Mixed helicities beyond four photons, additional electron loops,
  reducible diagrams and finite photon energies.
- A formal proof that starts from the QED functional integral. The Lean
  files check algebra and finite data under stated analytic hypotheses.
