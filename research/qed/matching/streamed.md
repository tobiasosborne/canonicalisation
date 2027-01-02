# Where the streamed rows come from

[streamed.csv](streamed.csv) holds the poles and the rational finite part of
one raw crossed pairing for $n=2$ to $50$. This page records the run that
produced them and the checks each row passed before it was stored.

## The run

One sequential pass of [generate.sh](../exchange/generate.sh) at revision
`8f259f3`, from a clean export of that commit, with g++ 13.3.0 on an Intel
Core i7-1365U with 30 GiB of RAM. The machine was shared. Rows 2 to 33 are
from a first process that began at 23:22:43 UTC on 1 January 2027 and was
killed when its session ended. Rows 34 to 50 are from a second process,
which ended with status 0. Neither wrote to standard error.

The generator and its inputs have not changed since `8f259f3`.

```bash
git diff --exit-code 8f259f3 HEAD -- research/qed/exchange/{generate.py,generate.sh,simplex.cpp,contract.inc,simplex.py,exchange.py} \
  research/qed/tables/*.{cpp,hpp,inc,py} research/qed/series research/qed/twoloop \
  research/qed/crossed/coefficients.csv research/qed/adjacent/bare.txt
bash research/qed/exchange/generate.sh {2..50}   # about 75 minutes on one core
```

`bash research/qed/exchange/stream.sh` runs the same command and compares
every row with the stored ones. It was added after the run. A complete
pass at `089bd2b`, from a clean export on the same machine, ran from 01:53:12
to 03:01:48 UTC on 2 January 2027 beside other jobs. **All 49 rows agreed.**

Rows 2 to 33 took eight minutes. The second process took 1:07:35 of wall
time and 4027 seconds of user time, with a peak of 2465 MiB. The
times of the individual rows are in UTC and include whatever else ran on the
machine.

| $n$ | Photons | Row written | Seconds since the previous row |
| ---: | ---: | --- | ---: |
| 34 | 68 | 2027-01-01 23:45:24 | 70 |
| 35 | 70 | 2027-01-01 23:47:03 | 99 |
| 36 | 72 | 2027-01-01 23:48:43 | 100 |
| 37 | 74 | 2027-01-01 23:50:48 | 125 |
| 38 | 76 | 2027-01-01 23:57:32 | 404 |
| 39 | 78 | 2027-01-02 00:03:08 | 336 |
| 40 | 80 | 2027-01-02 00:05:55 | 167 |
| 41 | 82 | 2027-01-02 00:08:33 | 158 |
| 42 | 84 | 2027-01-02 00:11:50 | 197 |
| 43 | 86 | 2027-01-02 00:15:28 | 218 |
| 44 | 88 | 2027-01-02 00:19:42 | 254 |
| 45 | 90 | 2027-01-02 00:24:07 | 265 |
| 46 | 92 | 2027-01-02 00:28:27 | 260 |
| 47 | 94 | 2027-01-02 00:33:24 | 297 |
| 48 | 96 | 2027-01-02 00:38:54 | 330 |
| 49 | 98 | 2027-01-02 00:44:59 | 365 |
| 50 | 100 | 2027-01-02 00:51:49 | 410 |

| File | SHA-256 |
| --- | --- |
| Raw output, 49 lines `n Xd Xs Xr Xzeta3` | `6e8d2a9d66147f1190317722e892fa567851540d4b1db2b954ac0e80b74d3629` |
| [streamed.csv](streamed.csv), its first four columns | `70c98d8071a67c84140fb02a035355054337d1b66604d60f93fe03b42dde8814` |
| [frozen.txt](../crossed/bulk/frozen.txt), the prediction | `bbe35fb94f880079764a8f749b3687cb403e1aa2a0eeb76460f2db367322d474` |

## The checks

Each of these is an exact comparison of fractions, made on all rows before
any of them was stored.

1. Rows 2 to 34 equal the earlier table, which came from a separate run.
   Rows 35 to 40 equal the raw output of an older, unfinished sweep at
   `6bb91bd`. Row 50 equals [hundred.txt](../exchange/hundred.txt) in every
   byte. That file's period column also follows from the scalar stream alone.
2. Both poles of all 49 rows equal the prediction of
   [hundred.py](../exchange/hundred.py), which uses no crossed integral.
3. The $\zeta(3)$ column equals the [cut projections](../crossed/coefficients.csv).
   The generator reads that column from the same table, so this only
   tests the output.
4. The finite part $X_r$ equals the [four-dimensional integral](../crossed/bulk/README.md)
   at all 49 orders.

The first three were run by hand on the raw file. The fourth, the poles
and the last row are repeated by `bash research/qed/check.sh --quick`.

## Nine rows were predicted blind

The four-dimensional values were written to [frozen.txt](../crossed/bulk/frozen.txt)
at 23:26:42 UTC on 1 January 2027, and committed as `23a234b` at 23:43:03.
The stream wrote its first row beyond $n=40$ at 00:08:33 UTC on 2 January,
**41 minutes after the prediction was fixed**, and the last of $n=41$ to
$49$ at 00:44:59. The older sweep had stopped with empty files at
$n=41,42,43$. All nine values agree exactly. The digest above is also
fixed in [compare.py](../crossed/bulk/compare.py).

The order $n=50$ was not blind. Its stream value was known since commit
`a6dc7cd` of 31 December. Both calculations use the finite two-loop jet
$V_1$ and the same [crossed trace](../series/kernel.py), so the test does not
cover these.
