"""Equal-field check by geometric powers in the unintegrated photon kernel.

Use independent Bernoulli input, expand the denominators at fixed w, integrate
each monomial with beta derivatives. Operates on dense integer polynomials.
"""
from fractions import Fraction as F
from math import comb, factorial, lcm

from oracle import add, mul, scale, weights


def powers(h):
    """Stream r and coefficient rows of (sigma-1)^r, scaled at degree n by d[n]."""
    m = len(h)-1
    d = [1]
    sigma = [[]]
    for n in range(1, m+1):
        d.append(lcm(h[n].denominator, *(d[i]*d[n-i] for i in range(1, n))))
        # k (u^(2n-1)+v^(2n-1)) from the explicit roots of X^2-X+k.
        a = 2*n-1
        factor = h[n].numerator * (d[n]//h[n].denominator)
        sigma.append([factor*(-1)**i*(a*comb(a-i, i)//(a-i)) for i in range(n)])
    yield 0, [(0, [1], 1)]
    active = sigma
    for r in range(1, m+1):
        # Rows at field degree n start at k^r, end at k^n.
        yield r, [(n, active[n], d[n]) for n in range(r, m+1)]
        out = [[] for _ in range(m+1)]
        for n in range(r+1, m+1):
            row = [0]*(n-r)
            for i in range(1, n-r+1):
                factor = d[n]//(d[i]*d[n-i])
                for j, a in enumerate(sigma[i]):
                    x = a*factor
                    for k, b in enumerate(active[n-i]):
                        row[j+k] += x*b
            out[n] = row
        active = out


def photon(a, b, j, r):
    """W moments for [P^r] w^j (1+P)^b / (1+wP)^a."""
    result = [0, 0, 0]
    for i in range(min(r, b)+1):
        l = r-i
        c = (-1)**l * comb(b, i) * comb(a+l-1, l)
        # weights(1,0,j) is 2 W_j.
        result = add(result, scale(F(c, 2), weights(1, 0, l+j)))
    return result


def electron(row, den, r):
    """epsilon A_r averaged over successive powers in a row.

    At r=0 only the constant row occurs. Divide W_0 out of weights(1,r,0).
    """
    u = [0, 0, 0]
    for i, a in enumerate(row):
        u = add(u, scale(a, weights(1, r+i, 0)))
    return scale(F(1, den), mul(u, [1, -1, 0]))


def bare_series(limit, bernoulli):
    """Bare z^n coefficients from the unintegrated kernel, orders -1..1."""
    h = [F(4**i, factorial(2*i))*bernoulli[2*i] for i in range(limit+1)]
    d = [(1-2*i)*a for i, a in enumerate(h)]
    hh, dh = mul(h, h), mul(d, h)
    # J^(-a), sigma^b, w^j, k^t in the mass, spectator, and plane terms.
    kinds = [(2, 2, 0, 0), (2, 1, 0, 1), (2, 2, 1, 0), (2, 1, 1, 1),
             (3, 3, 1, 0), (3, 2, 1, 1)]
    avg = [[[0, 0, 0] for _ in h] for _ in kinds]
    for r, rows in powers(h):
        ws = [photon(a, b, j, r) for a, b, j, _ in kinds]
        for n, row, den in rows:
            us = [electron(row, den, r+t) for t in (0, 1)]
            for values, w, (_, _, _, t) in zip(avg, ws, kinds):
                values[n] = add(values[n], mul(w, us[t]))

    out = {}
    for n in range(2, limit+1):
        p = 2*n-2
        factors = [mul([p, 2, 0], [4, -2, 0]), [-8*p, -16, 0],
                   [0, -2, 2], [0, 8, 0], [4, -4, 0], [-8, 0, 0]]
        v = [0, 0, 0]
        terms = zip((hh, h, hh, h, dh, d), factors, kinds)
        for i, (q, f, (_, _, _, t)) in enumerate(terms):
            term = [0, 0, 0]
            for j in range(n+1-t):
                term = add(term, scale(q[j], avg[i][n-j-t]))
            v = add(v, mul(f, term))
        for j in range(1, p):
            v = mul(v, [j, 2, 0])
        out[n] = tuple(scale(F(-1, 4**(n+1)), v))
    return out
