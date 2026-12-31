# Three-loop spinor QED in a physical self-dual background

This research folder supplies **bare** vacuum integrals. It does not evaluate
the three-loop masters or include the mass subtractions. From any directory
run `bash /absolute/path/to/research/qed/background/check.sh`. Regenerate
with `python3 generate.py 2 z2.json` in this directory.

## Reduction contract

Put \(b=ef/m^2\), \(z=4b^2\), \(a=\alpha/\pi\), \(d=4-2\epsilon\) and
\(R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon)\). Use the physical electron
mass and Thomson charge, with \(eF\) held fixed. The terms in
[z2.json](z2.json) include the spin trace with \(\operatorname{tr}1=4\)
and give the coefficient of **\(b^4\)** for each individual pairing.

A term contributes the rational function `num(d)/den(d)`, both integer
polynomials in ascending degree, times

$$
\int\prod_{k=p,q,r}\frac{d^dk}{\pi^{d/2}}\prod_{i=1}^6 D_i^{-\mathrm{powers}_i},
\quad
D=(1+p^2,1+(p+q)^2,1+(p+r)^2,1+(p+q+r)^2,q^2,r^2).
$$

Zero and negative powers are intentional. Let \(A_n,B_n\) be the sums
for AABB and ABAB at order \(b^{2n}\). The contribution to
\([z^n]\mathcal L^{(3)}/m^4\) is

$$
-\frac{a^2R^3}{8\pi^2}\,
\frac{2 A_n+B_n}{128\,4^n\,\Gamma(1+\epsilon)^3}.
$$

Thus the divisor for the four-photon input is 2048 before removing the
three gamma factors. The two adjacent Wick pairings share one integral by
cyclicity. The crossed pairing occurs once. No external polarisation
multiplicity is included.
