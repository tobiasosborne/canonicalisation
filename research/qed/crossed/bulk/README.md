# Four-dimensional regulated bulk

Run *python3 -B checks.py 5* from this folder. This computes the
projective crossed integral through order ten in the field. The initial
implementation accepts arbitrary orders. It retains the full trace
and all endpoint terms of a specific analytic regulator. It is an
intermediate quantity for the UV subtraction calculation.

For the arc durations $x=s_1+s_2$, $y=s_2+s_3$, set $\sum_i s_i=1$.
At Wick rank $k$ use $\Gamma(2n-k)$ and multiply the integrand by
$[x(1-x)y(1-y)]^\rho$. The gamma is **independent of $\rho$**.
The output dictionary is keyed by (Laurent degree in $\rho$, period).
Period 0 means the rational part, 1 means $\log 2$, 2 and 3 mean
the corresponding zeta values. A residual harmonic cutoff is labelled
4. The last two nonphysical terms (1 and 4) are required to cancel.
Only the sum over ranks has the interpretation used here.

To obtain the dimensionally regulated raw crossed finite coefficient,
apply the UV and evanescent conversion separately. The $\zeta(3)$
channel agrees with the independent [cut calculation](../banana.md).
This includes the previously blind checks at seven and eight photon
pairs. The conversion changes the rational term and cancels $\zeta(2)$.
