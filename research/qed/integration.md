# What came out of the interrupted work

Several strands of the analytic QED calculation stopped mid-way at the end
of December 2026. This record says what became of each one: where the
result lives, how to check it and what it leaves open. Add a row when a
strand is settled, including when the answer is to drop it.

| Result | Canonical home | Evidence and commands | Limitations | Disposition |
| --- | --- | --- | --- | --- |
| A four-dimensional calculation of the crossed finite coefficient $X_r$ for $n=2$ to $50$ (100 photons) | [crossed/bulk](crossed/bulk/README.md), values in [coefficients.csv](crossed/bulk/coefficients.csv) | `bash research/qed/crossed/check.sh` compares with every stored stream row (now $n=2$ to $34$, and $50$). `--full` integrates all 49 rows again. | Exact agreement at finitely many orders, with no theorem for all $n$. The heat kernel and the two-loop jet $V_1$ are common to both routes. Details below. | Merged from `ed1653a`, then audited and extended. |
| A right-angle projection that tests the ++−− coefficient at four photons, on every master in $\mathbb Q(d)$ | [labelled](labelled/README.md#a-third-projection-at-right-angles), claim in [normal.first.json](labelled/inputs/normal.first.json) | `bash research/qed/labelled/check.sh --quick` checks the saved claim, the lower loops and altered inputs. `check.sh --emit DIR` recomputes it, `certify.sh DIR --normal` replays the reduction in compiled Lean. | Shares the diagram list, trace recursion, tensor solver and reduction with the mixed sum. A common factor in all labelled sums is invisible to it. The next row fixes that factor. | Merged from `5de3489`, then audited and extended. |
| A rank-two background that gives the ++−− coefficient without labelled diagrams, on every master in $\mathbb Q(d)$ | [background](background/README.md#a-magnetic-field-of-rank-two) for the field, [labelled](labelled/README.md#a-check-without-labelled-diagrams) for the comparison, claim in [plane.first.json](masters/plane.first.json) | `bash research/qed/background/check.sh` tests the integrand, `bash research/qed/masters/check.sh` regenerates and replays the claim, `bash research/qed/ibpcert/check.sh 2` replays it in compiled Lean, `python3 -B research/qed/labelled/probes.py` compares five probes. All are part of `--quick`. | Shares the scalar reduction and master values with the labelled sums, and the generator with the self-dual background. Four photons only. | Merged from `d6ae3ec`, then completed. |
| A second derivation of the crossed projections: 232 trace modes, `B_lead` for $n=2$ to $50$, the parent traces, the minors and the ultraviolet census | [independent](independent/README.md) | `bash research/qed/independent/check.sh` (15 seconds) compares with the producers and all five stored tables, replays the 49 residues in the Lean kernel and runs the mutations. Part of `--quick`. | Shares the heat kernel, the signed moment rule and the cuts with the producers. Does not recompute `Xr`, `Ar`, `R0` or the derivation of `G_lead`. | Merged from `9b6c14d`, then completed. |
| A kernel enumeration of the ultraviolet faces of the crossed diagram, and the integer scale that clears its photon endpoints | [exchange](exchange/README.md#2-regulator-matching), [simplex.md](exchange/simplex.md#3-photon-endpoints) | `bash research/qed/exchange/check.sh` checks [Faces.lean](exchange/Faces.lean) on all 64 sets of shrinking edges and compares its support formulas with the signed minors. Part of `--quick`. | The support formulas are inputs to the Lean proof. The passage from exponents to convergent sectors remains a paper argument. | Merged from `fa7e946`, then repaired and audited. |

## The four-dimensional crossed calculation

**Recovered.** The draft `ed1653a` had never been run. It contained the
accelerated evaluator, the 49 rows and the algebra in
[Bulk.lean](crossed/bulk/Bulk.lean). All rows were reproduced exactly.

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

- Stream rows $n=35$ to $49$ are not stored here yet. The values in
  [frozen.txt](crossed/bulk/frozen.txt) were fixed before the stream
  reached $n=41$, so rows $41$ to $49$ will be a blind test. Adding them
  to [streamed.csv](matching/streamed.csv) and raising `COMPLETE_TO` in
  [match.py](matching/match.py) is enough for the comparison to use them.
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
