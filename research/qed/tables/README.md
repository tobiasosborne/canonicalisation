# Scalar moments of the alternating circuit

For the single crossed graph of [series §5](../series/README.md), the C++17
header [moments.hpp](moments.hpp) returns one of two Laurent projections
at powers $-3,-2,-1,0$ of

$$
m(a,b,c,d;e,f) = \frac{a! b! c! d!}{\Gamma(1+\epsilon)^3}
X_{H-\epsilon}(a+1,b+1,c+1,d+1,e,f).
$$

There are no photon factorials, spin factors or diagram weights.
The default stream gives the rational channel $P+Q$ in the series basis
$P+QG+V\mathcal B$. Pass `qed::tables::Projection::zeta3` as a third
constructor argument for the coefficient of $\zeta(3)$ in the same four
slots. For example, at $H=2$ the unit integral has rational row
$(0,0,0,0)$ and $\zeta(3)$ row $(0,0,2,6)$. Other finite periods can
occur when $a+b+c+d+e+f \le 3H-4$.

Compile with `-std=c++17 -O3` and link with `-lgmpxx -lgmp`. A single
stream covers all photon powers for one dimension.

```cpp
#include "moments.hpp"
void example() {
    int H = 4, limit = 204;
    qed::tables::Stream t(H, limit);
    while (t.next()) {
        for (int e = 1; e < H; ++e) for (int f = 1; f < H; ++f) {
            int n = t.degree() - e - f;
            if (n < 0 || n > limit) continue;
            const auto& row = t(0, n, 0, 0, e, f);
            mpq_class finite(row[3], t.scale());
            finite.canonicalize();
        }
    }
}
```

* $H=2,3,4$, $1\le e,f < H$. Nonnegative electron indices have minimum
  zero and sum at most `limit`. The implementation accepts bounds 0–506.
  The target here is 204. All calls refer to the current layer of
  $a+b+c+d+e+f$, increasing from 2 through $\text{limit}+2(H-1)$.
* The returned `const std::array<mpz_class,4>&` is valid only until the
  next advance. The constant positive denominator `scale()` belongs to
  the stream. Its value may depend on $H$ and the requested limit.
* Bad input, missing seeds, singular pivots and inexact integer division
  throw. Discard the stream after any construction or advance failure.
  Resource exhaustion or interruption gives no completed table.

Run `bash research/qed/tables/check.sh` from the repository root.
Add `--full` to enumerate the entire degree-204 support. Both variants
run Lean and regenerate the exceptional rows with both previous bubble
algorithms. They compare both projections on all 1,176 scalar rows through
electron degree six with the full regulator-dependent reduction, replay
six rows at the upper degree modulo a prime, check reflections and Euler
scaling, and test altered, repeated and missing rows.
