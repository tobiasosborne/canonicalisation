"""Independent proper-time cutoff calculation. No Bernoulli or digamma input."""

from fractions import Fraction as Q
from math import factorial


def multiply(p, q):
    """Cauchy product through the common truncation order."""
    return [sum(p[j] * q[i-j] for j in range(i+1)) for i in range(len(p))]


def divide(p, unit):
    """Coefficients of p / unit, given unit[0] = 1."""
    if unit[0] != 1:
        raise ValueError("expected constant coefficient 1")
    out = []
    for i, c in enumerate(p):
        out.append(c - sum(unit[j] * out[i-j] for j in range(1, i+1)))
    return out


def cutoff(last, finite=Q(5, 6)):
    """Yield n, A, B and the two independent coefficients of D=log(Λ²/m²)−γ."""
    if last < 2:
        raise ValueError("interaction terms start at n=2")
    # Variable y². Construct C, S and L by series division from the exponential.
    h = [Q(1, factorial(2*j+1)) for j in range(last+1)]  # sinh(y)/y
    g = [Q(1, factorial(2*j)) for j in range(last+1)]    # cosh(y)
    c = divide(g, h)
    s = divide([Q(1)] + [Q(0)]*last, multiply(h, h))
    log_h = [Q(0)] + [c[j] / (2*j) for j in range(1, last+1)]
    u = multiply(c, s)
    v = multiply(u, log_h)
    w = multiply(s, log_h)
    harm = [Q(0)]
    for j in range(1, 2*last-1):
        harm.append(harm[-1] + Q(1, j))
    for n in range(2, last+1):
        p = 2*n - 3
        norm = Q(factorial(p), 8 * 4**n)
        one = -norm * s[n]
        bare = norm * (s[n-1] + u[n]*harm[p] + v[n]
                       + 2*(p+1)*(s[n]*harm[p+1] + w[n]))
        bare_log = norm * (u[n] + 2*(p+1)*s[n])
        mass_log = Q(3, 2) * (2-2*n) * one
        yield n, one, bare - finite*mass_log, bare_log, mass_log
