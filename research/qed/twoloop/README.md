# Two-loop spinor Euler–Heisenberg coefficients

This directory computes the local 1PI weak-field series from a single
massive electron loop with one exchanged photon. All fields are constant.
The regulator is \(d=4-2\epsilon\) with four physical external dimensions
and \(\operatorname{tr}1=4\). The renormalized parameters are the pole mass
and the Thomson charge. The calculation drops the vacuum and Maxwell terms.

Run [check.sh](check.sh) from any directory. The Python part needs only
the standard library. Run `python3 -B sunset.py 3 --depth 1` here for
six photons. [sunset.py](sunset.py) is the producer and [checks.py](checks.py)
holds the comparison values. [oracle.py](oracle.py) independently evaluates
the unexpanded propagator factors by Clifford multiplication and interpolation.

## Interface for mass insertions

For Euclidean planes \(F_{12}=B,F_{34}=C\), set
\(x=(eB/m^2)^2, y=(eC/m^2)^2, a=\alpha/\pi\) and
\(R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon)\).
Multiply every returned loop-\(L\) coefficient by
\(-m^4 a^{L-1}R^L/(8\pi^2)\).
At fixed \(eF\) and scales, \(m\partial_m\) multiplies the bare coefficient of
degree \(n\) including its prefactor by \(4-4n-2L\epsilon\).
The API uses exact fractions and tuples in **increasing** powers of
\(\epsilon\), with inclusive bounds.

| Function | Term | Powers |
| --- | --- | --- |
| `one(i,j,k)` | one-loop \(x^i y^j\) | 0 to k |
| `bare(i,j,k)` | sunset | −1 to k |
| `insertion(i,j,k)` | one-loop on-shell mass insertion | −1 to k |
| `total(i,j,k)` | their sum, with a pole check | −1 to k |
| `self_dual(n,k)` | pair of one-loop and bare sunset coefficients of \(z^n\), \(z=4x=4y\) | 0 to k+1, −1 to k |

For example, `self_dual(n,1)` gives the following triples.

| n | One loop | Bare two loops |
| --- | --- | --- |
| 2 | 1/240, 1/240, 0 | −1/80, −3/320, 671/25920 |
| 3 | −1/1008, −11/6048, −1/1008 | 1/168, 263/20160, 827/115200 |

For a general field the finite answers for \((x^2,xy,y^2)\) are
\((-1/45,1/9,-1/45)\) at one loop and \((-8/81,199/324,-8/81)\) at two.
They agree with [Körs and Schmidt, eq. (58)](https://arxiv.org/pdf/hep-th/9803144#page=12).
The self-dual comparison uses [Dunne and Schubert, eq. (1.5)](https://arxiv.org/pdf/hep-th/0205004).
