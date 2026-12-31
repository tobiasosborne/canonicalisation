# One adjacent pairing at three loops

[bare.txt](bare.txt) gives the raw coefficient of $b^{2n}$ for a single
AABB pairing, normalized by $\Gamma(1+\epsilon)^3$, in the
[series conventions](../series/README.md). Each line gives $n$, the
double pole, the simple pole, the finite rational part and the multiplier
of $\zeta(3)$ in that order. This is a bare graph, with no on-shell
matching or crossing included.

Run `bash research/qed/adjacent/check.sh` to check against saved momentum
and position-space results. Add `--full` to regenerate the complete file
through 100 photons. From this directory use `python3 -B adjacent.py 6`
to generate through twelve photons. [adjacent.py](adjacent.py) needs
only Python 3.10+ and the existing [lower-loop
coefficients](../twoloop/diagonal.py). The callable `batch(N,lower)`
takes that lower-loop table explicitly, or generates it if omitted.
