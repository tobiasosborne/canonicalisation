# What came out of the interrupted work

Several strands of the analytic QED calculation stopped mid-way at the end
of December 2026. This record says what became of each one: where the
result lives, how to check it and what it leaves open. Add a row when a
strand is settled, including when the answer is to drop it.

| Result | Canonical home | Evidence and commands | Limitations | Disposition |
| --- | --- | --- | --- | --- |
| A four-dimensional calculation of the crossed finite coefficient $X_r$ for $n=2$ to $50$ (100 photons) | [crossed/bulk](crossed/bulk/README.md), values in [coefficients.csv](crossed/bulk/coefficients.csv) | `bash research/qed/crossed/check.sh` compares with every stored stream row (now $n=2$ to $34$, and $50$). `--full` integrates all 49 rows again. | Exact agreement at finitely many orders, with no theorem for all $n$. The heat kernel and the two-loop jet $V_1$ are common to both routes. Details below. | Merged from `ed1653a`, then audited and extended. |
| A right-angle projection that tests the ++−− coefficient at four photons, on every master in $\mathbb Q(d)$ | [labelled](labelled/README.md#a-third-projection-at-right-angles), claim in [normal.first.json](labelled/inputs/normal.first.json) | `bash research/qed/labelled/check.sh --quick` checks the saved claim, the lower loops and altered inputs. `check.sh --emit DIR` recomputes it, `certify.sh DIR --normal` replays the reduction in compiled Lean. | Shares the diagram list, trace recursion, tensor solver and reduction with the mixed sum. A common factor in all labelled sums is invisible to it. | Merged from `5de3489`, then audited and extended. |
| A rank-two background that gives the ++−− coefficient without labelled diagrams | None yet. The draft is `origin/wip/2026-12-31/qed-analytic-background` at `d6ae3ec`. | None public. See below. | Not merged, not documented as a result. | **Open.** |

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

**Open: the rank-two background.** In a magnetic field $F=fJ$ with $J$ of
rank two, $X=2f^2$ and $Y=0$. In the self-dual field of rank four,
$X=4f^2$ and $Y^2=-X^2$. Let $R_2,R_4$ be the coefficients of $b^4$ for one
pairing and $w=2,1$ the number of pairings of type AABB, ABAB. The expected
relations are $wR_4=P$ and $8wR_2=P+2M$. Lean checks this algebra
(`constant_fields`, `rank_prediction`, `background_probes` in
[Diagram.lean](labelled/Diagram.lean)).

Trial runs of the draft in a scratch directory, with its own generator and
the reduction of [masters](masters/README.md), gave these results.

- The default rank-four input is byte-identical to [z2.json](background/z2.json).
- The second relation holds on each master in both channels over $\mathbb Q(d)$.
- At order $b^2$ the rank-two coefficient is half the rank-four one on each
  master, as the single invariant $X$ requires.

These are observations, not a public check. To finish:

1. Merge `d6ae3ec`. Add a `--rank 2` option to
   [generate.py](background/generate.py). Generation takes seconds.
2. Store the reduced claim and input digest beside the
   [other master claims](masters/README.md). Replay them with
   [replay.py](masters/replay.py) and the compiled Lean checker.
3. Compare the rank-two integrand with the finite-dimensional inverse in
   [oracle.py](background/oracle.py), and its tensor averages between the
   two projection codes. Add mutations that confuse the rank of $J$ with
   $\operatorname{tr}1=4$.
4. Add the two background rows to [probes.py](labelled/probes.py). They fix
   the normalisation that the labelled sums cannot see.
5. Extend the derivation in [background](background/README.md): one plane
   gives $B^2=-1$, $A=\sec(ws)$ and spin factor $1+tB$.
