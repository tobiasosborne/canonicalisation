# Bare three-loop vacuum integrals

The two skeletons share one exact reduction over ℚ(d) to three scalar
masters. Run `bash check.sh` here for the independent checks, or point
`python3 evaluate.py /path/to/z2.json` at a background expansion. Python
3.10+ suffices for the reduction, with no third-party packages.

The input is an array, or a dictionary with separate `AABB` and `ABAB`
arrays. For instance, one crossed tetrahedron is

```json
[{"powers":[1,1,1,1,1,1],"num":[1],"den":[1]}]
```

The two nonempty integer coefficient arrays give the numerator and
denominator in ascending powers of d. Powers act on the following Euclidean
denominators in order, at mass one.

$$
 A=p^2+1,\quad B=(p+q)^2+1,\quad C=(p+r)^2+1,\quad
 H=(p+q+r)^2+1,\quad U=q^2,\quad V=r^2.
$$

The per-loop measure is $d^d k/\pi^{d/2}$. Negative powers insert
numerators. `masters` reports coefficients of T, M, N in the order of
[Baikov's three masters](https://arxiv.org/pdf/hep-ph/9603267#page=3)
after reordering the lines and changing basis order. T has indices
(1,1,1,0,0,0), M has (0,1,1,0,1,1), N has (1,1,1,1,0,0).
`overGammaCubed` gives the Laurent coefficients divided by
$\Gamma(1+\epsilon)^3$ for $d=4-2\epsilon$. A missing monomial or exponent
through the requested order means zero. The default is through the finite
part. Use `--through k` to change it, or `--masters-only` for the
unexpanded rational reduction. Out-of-table requests fail.

No skeleton weights, trace conventions, signs, field or coupling factors
are added. To convert each bare scalar integral to three Fourier measures
multiply by $(4\pi)^{-3d/2}$ and restore the mass factor
$(m^2)^{3d/2-\sum n_i}$. Keep any mass powers in the numerator coefficients
separate. No subtractions are performed.

The expansion of N/T uses [Schröder and Vuorinen, Eq. (6.13)](https://arxiv.org/pdf/hep-ph/0503209#page=14).
In the output L means $\log 2$, a4 and a5 mean
$\operatorname{Li}_{4,5}(1/2)$ and zeta3 and zeta5 denote zeta values.

## First blind four-photon calculation

The unweighted $b^4$ inputs from the background calculation include the
spin trace. Their SHA-256 is in [z2.first.sha256](z2.first.sha256).
[z2.first.json](z2.first.json) contains the three full rational
coefficients as well as these results after division by
$\Gamma(1+\epsilon)^3$. Both cubic poles vanish.

| skeleton | terms | distinct signed square orbits | $\epsilon^{-2}$ | $\epsilon^{-1}$ | finite |
| --- | ---: | ---: | ---: | ---: | --- |
| AABB | 1,293 | 663 | $112/5$ | $332/15$ | $-281026/405 + 512\zeta(3)$ |
| ABAB | 3,637 | 717 | $-32/5$ | $176/15$ | $1885163/1620 - 38257\zeta(3)/40$ |

Here $b=eB/m^2$ and $z=4b^2$ on the self-dual slice. The conversion
from $b^4$ to $z^2$ contributes $1/16$, independently of the diagram
weights. Each row is a bare scalar sum.

To repeat both routes with the same external input, run

```sh
python3 evaluate.py /path/to/z2.json | diff -u z2.first.json -
python3 replay.py /path/to/z2.json z2.first.json
```

[replay.py](replay.py) is an independent finite-part check. It imports
no producer modules. It reconstructs the Cartesian rows, chooses another
pivot order, computes two-mass moments via a tensor source, and propagates
exact Laurent series with explicit precision. It checks each reduced
coefficient through $\epsilon^3$ and the Laurent result through the finite
part. It does not certify rational-function equality at higher orders.
Its master input is [Grozin, Smirnov and Smirnov,
Eqs. (3.1)–(3.3)](https://arxiv.org/pdf/hep-ph/0609280#page=8).
The two methods share the physical master conventions and mathematical
IBP identities. Agreement checks the scalar integration step conditional
on the input and those identities.

[Masters.lean](Masters.lean) checks the general IBP eliminations,
the symmetry generators and signed transport, the Schwinger determinant
and its two insertion polynomials, photon descent and the soundness of
weighted row replay over a field. Its hypotheses `IBP` and `Routing`
separate analytic and change-of-variables obligations. The field can
contain the dimensional regulator. The Python runs are separate
implementations. The Lean theorems do not assert that the Python
interpreter, JSON parsing, master evaluations or analytic continuation
are correct.
