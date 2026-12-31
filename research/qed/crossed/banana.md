# The massive banana and the crossed ζ(3) multiplier

[coefficients.csv](coefficients.csv) is comma-separated ASCII with one
header and 49 data rows. Each number after $n$ is an exact fraction in
lowest terms, with a positive denominator omitted when it is one.

| Field | Meaning |
| --- | --- |
| `n` | Half the photon count, $2\le n\le50$ |
| `G_lead` | $[\epsilon^{-3}]Q=m(4)/3$ from the [mixed master](README.md) |
| `B_lead` | $[\epsilon^0]V$ from the four-mass cut |
| `X_zeta3` | $8[\epsilon^{-3}]Q+7[\epsilon^0]V$ |

These are **raw** $b^{2n}$ coefficients for the single bare ABAB pairing,
full spin trace, divided by $\Gamma(1+\epsilon)^3$. Use the
[series conventions](../series/README.md) for all prefactors.
The table excludes the adjacent pairing and counterterms.

Run `python3 -B research/qed/crossed/table.py 50` to print the table, or
pass `--check` to compare with the stored rows. Python 3.10+ suffices.
[banana.py](banana.py) evaluates every order through its integer input.
The only finite set of modes comes from the Wick and photon structure
in [modes.py](modes.py). The method uses two arc integrals and a signed
radial moment. Expanding only the three separated univariate series
leaves 92 summands independent of photon number.

[banana_checks.py](banana_checks.py) compares scalar moments with the
older dimension-dependent IBP, checks the radial derivatives and compares
the low orders with the prior crossed results. The tests include omitting
one sign of the radial integral, changing an endpoint moment and changing
one finite coefficient. An interrupted or failed check supplies no result.
