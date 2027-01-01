# What came out of the interrupted work

Several strands of the analytic QED calculation stopped mid-way at the end
of December 2026. This record says what became of each one: where the
result lives, how to check it and what it leaves open. Add a row when a
strand is settled, including when the answer is to drop it.

| Result | Canonical home | Evidence and commands | Limitations | Disposition |
| --- | --- | --- | --- | --- |
| A four-dimensional calculation of the crossed finite coefficient $X_r$ for $n=2$ to $50$ (100 photons) | [crossed/bulk](crossed/bulk/README.md), values in [coefficients.csv](crossed/bulk/coefficients.csv) | `bash research/qed/crossed/check.sh` compares with every stored stream row (now $n=2$ to $34$, and $50$). `--full` integrates all 49 rows again. | Exact agreement at finitely many orders, with no theorem for all $n$. The heat kernel and the two-loop jet $V_1$ are common to both routes. Details below. | Merged from `ed1653a`, then audited and extended. |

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
