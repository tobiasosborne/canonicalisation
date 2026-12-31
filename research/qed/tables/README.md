# Rational moments of the alternating circuit

For the single crossed graph of [series §5](../series/README.md), the C++17
header [moments.hpp](moments.hpp) returns the four **rational components**
at powers $-3,-2,-1,0$ of

$$
m(a,b,c,d;e,f) = \frac{a! b! c! d!}{\Gamma(1+\epsilon)^3}
X_{H-\epsilon}(a+1,b+1,c+1,d+1,e,f).
$$

There are no photon factorials, spin factors or diagram weights. In the
series basis $P+QG+V\mathcal B$ the projection is $P+Q$. A zero row
need not be a zero integral. For instance the unit integral at $H=2$
has a $2\zeta(3)/\epsilon$ pole but its rational row vanishes.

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
regenerate the exceptional rows with both of the previous bubble algorithms,
compare all 1,176 rational rows through electron degree six with the full
regulator-dependent reduction and test altered, repeated and missing rows.
