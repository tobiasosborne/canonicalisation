"""Signed dual moments in delta² and formal coefficient residues in T.

All rows use ascending powers. An input limit N means field powers through
b**(2*N). No primary producer code or stored coefficients enter this file.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, lcm

HALF = Q(1, 2)


@cache
def half_rising(j):
    """(1/2)_j on both sides of zero."""
    if j == 0:
        return Q(1)
    if j > 0:
        return (j-HALF)*half_rising(j-1)
    return half_rising(j+1)/(j+HALF)


@cache
def moment(k, a, c, j):
    """The shared analytic input from crossed/banana.md §2."""
    return (Q((-1)**(k+a+c+1)*factorial(a)*factorial(c), factorial(k+1))
            * half_rising(j)*half_rising(j-k-1)
            / half_rising(j+a-k)/half_rising(j+c-k))


def jacobian(k, a, c, j, h, functional=moment):
    """[D^j] t^(2h) (1+D(t-1/t)^2/4)^(-1/2), D=delta²."""
    value = sum((-1)**z*comb(2*j, z)*functional(k, a, c, z-j+h)
                for z in range(2*j+1))
    return Q((-1)**j*comb(2*j, j), 16**j)*value


# Entries (degree in D, degree in t², coefficient). Include the centre
# denominator separately as (1-D)^(-v), v = abs(radial frequency).
NUMERATOR = (
    ((0, 0, 1),),
    ((0, 0, 1), (1, 1, HALF), (1, 0, -HALF)),
    ((0, 0, 1), (1, 1, 2), (1, 0, -1), (2, 2, HALF), (2, 1, -1), (2, 0, HALF)),
)


@cache
def radial(k, a, c, v, order):
    row = [sum(w*jacobian(k, a, c, j-i, h) for i, h, w in NUMERATOR[v] if i <= j)
           for j in range(order+1)]
    for _ in range(v):
        for j in range(1, len(row)):
            row[j] += row[j-1]
    return tuple(row)


@cache
def ode(f, alpha, order):
    """exp(f atanh s) (1-s²)^(-alpha), via (1-s²)y'=(f+2 alpha s)y."""
    row = [Q(1), Q(f)]
    for j in range(1, 2*order+1):
        row.append((f*row[j]+(j-1+2*alpha)*row[j-1])/(j+1))
    return tuple(row)


@cache
def arc(d, r, v, frequency, order):
    """Factor out T^(d%2) and integrate each remaining even power."""
    weights = ode(frequency, r+HALF+v*HALF, order)
    row = []
    for s in range(order+1):
        l = s+(d+1)//2
        row.append(0 if l+r < 0 else weights[2*s+d%2]*half_rising(l)*half_rising(r)
                   / factorial(l+r))
    return tuple(row)


def clear(row):
    scale = lcm(*(q.denominator for q in row))
    return scale, [v.numerator*(scale//v.denominator) for v in row]


def conv(p, q, order):
    """Clear once per input before the truncated product."""
    dx, x = clear(p)
    dy, y = clear(q)
    out = [0]*(order+1)
    for i, xi in enumerate(x[:order+1]):
        if xi:
            for j, yj in enumerate(y[:order-i+1]):
                out[i+j] += xi*yj
    return [Q(t, dx*dy) for t in out]


@cache
def arc_pair(k, a, c, v, ell, m, d, order):
    result = [0]*(order+1)
    for j, r in enumerate(radial(k, a, c, v, order)):
        if r:
            x = arc(d, j+c-k, v, ell, order-j)
            y = arc(d, j+a-k, v, m, order-j)
            for i, z in enumerate(conv(x, y, order-j)):
                result[i+j] += r*z
    return tuple(result)


def polynomials(data, limit):
    """Three rows. Entry i in row k multiplies b^(k+1) T^(2i-k-5)."""
    if type(limit) is not int or limit < 2:
        raise ValueError("expected integer pair count >= 2")
    order = limit+2
    rows = [[0]*(order+1) for _ in range(3)]
    for (k, a, c, o, ell, m, nu), weight in data.items():
        v = abs(nu)
        if not (0 <= a <= k <= 2 and 0 <= c <= k and v <= 2):
            raise ValueError("unsupported physical mode")
        for d in range(v+1):
            tpow = a+c-3*k-1+d+2*(d % 2)
            wt = weight*Q(2)**(k-1-a-c)*comb(v, d)*(-1 if nu < 0 else 1)**d
            parity = (tpow+k+1) % 2
            offset = (tpow+parity+k+5)//2
            if offset < 0:
                raise ArithmeticError("missing Laurent terms")
            if offset > order:
                continue
            row = arc_pair(k, a, c, v, ell, m, d, order)
            g = ode(o, -(2+k+HALF*v), order)[parity::2]
            for i, val in enumerate(conv(row, g, order-offset)):
                rows[k][offset+i] += wt*val
    return rows


def extract(rows, limit):
    """Coefficient residue with b=2 atanh(T). Use ordinary series division.

    The Lean replay instead advances the weighted rows by differentiating
    the inverse powers, without taking any of these divisions as input.
    """
    order = limit+2
    if len(rows) != 3 or any(len(row) != order+1 for row in rows):
        raise ValueError("incomplete rank polynomials")
    u = [Q(1, 2*i+1) for i in range(order+1)]
    inv = [Q(1)]
    for i in range(1, len(u)):
        inv.append(-sum(u[i-j]*inv[j] for j in range(i)))
    series = [1]*(order+1)
    ans = defaultdict(int)
    for r in range(1, 2*limit+1):
        series = conv(series, inv, order)
        for k, row in enumerate(rows):
            if (r+k) % 2 or not 4 <= r+k <= 2*limit:
                continue
            n = (r+k)//2
            sm = sum(row[i]*series[n+2-i] for i in range(n+3))
            ans[n] += Q(factorial(r-1), 2**(r-1))*sm
    return dict(sorted(ans.items()))
