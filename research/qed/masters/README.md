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
