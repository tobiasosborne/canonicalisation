"""The finite crossed massive banana coefficient via three separated moments.

All arrays are low degree first. X and Y in the code are the rescaled arc
coordinates. T = tanh(b/2), and eta satisfies eta = delta² (1+eta)²/4.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, lcm

from modes import modes


@cache
def half(j):
    """(1/2)_j for signed j."""
    if j >= 0:
        return Q(factorial(2*j), 4**j*factorial(j))
    return (-1)**(-j)/half(-j)


@cache
def mellin(k, a, c, j):
    """Integral of t^(2j) against the radial symbol, both signs of t."""
    return ((-1)**(a+c+k+1)*Q(factorial(a)*factorial(c), factorial(k+1))
            *half(j)*half(j-k-1)/(half(j+a-k)*half(j+c-k)))


def conv(p, q, n):
    """Truncated product. Use a single common denominator per operand."""
    def clear(row):
        scale = lcm(*(x.denominator for x in row))
        return scale, [x.numerator*(scale//x.denominator) for x in row]
    a, left = clear(p)
    b, right = clear(q)
    out = [0]*(n+1)
    for i, x in enumerate(left[:n+1]):
        if x:
            for j, y in enumerate(right[:n-i+1]):
                out[i+j] += x*y
    return [Q(x, a*b) for x in out]


def binomial(a, n):
    x = [1]
    for j in range(1, n+1):
        x.append(x[-1]*Q(a-j+1, j))
    return x


@cache
def radial(k, a, c, v, n):
    """Even part of exp(v w) times the radial Jacobian and centre factor.

    Table keys are degrees of eta and t² in (1-eta²)^v cosh(v w).
    """
    ch = [{(0,0): 1},
          {(0,0): 1, (2,0): 1, (1,1): 2},
          {(0,0): 1, (4,0): 1, (2,0): 6, (1,1): 8, (3,1): 8, (2,2): 8}][v]
    ps = binomial(Q(-1, 2), n)
    z = [0]*(n+1)
    for (i, d), w in ch.items():
        for l in range(n-i+1):
            for r in range(n-i-l+1):
                z[i+l+r] += ps[l]*ps[r]*mellin(k, a, c, d+r-l)*w
    # (1+eta) / (1-eta²)^v / (1-delta²)^(v/2) = (1+eta)/(1-eta)^(2v).
    z = conv(z, [1, 1], n)
    z = conv(z, [(-1)**j*x for j, x in enumerate(binomial(-2*v, n))], n)
    # Lagrange substitution of eta into z.
    return [z[0]] + [sum(Q(i*comb(2*j, j-i), j*4**j)*z[i] for i in range(1, j+1))
                     for j in range(1, n+1)]


@cache
def beta(l, r, h, n):
    """Arc moment in T². Reciprocal gamma at a nonpositive integer vanishes."""
    z = []
    for d in range(n+1):
        if l+r+d < 0:
            z.append(0)
        else:
            z.append(half(l+d)*half(r)*half(r+h+d)/(
                half(r+h)*factorial(l+d+r)*factorial(d)))
    return z


def signbin(m):
    return [(-1 if m < 0 else 1)**j*comb(abs(m), j) for j in range(abs(m)+1)]


def combine():
    """Parity and exchange leave 92 separated terms, independent of order."""
    z = defaultdict(int)
    for (k, a, c, o, l, m, v), weight in modes().items():
        p = abs(v)
        if p > 2 or any((p+u) % 2 for u in (l, m, o)):
            raise ValueError("unsupported angular mode")
        for d, w in enumerate(signbin(v)):
            for e, x in enumerate(signbin(l)):
                if (d+e) % 2:
                    continue
                for f, y in enumerate(signbin(m)):
                    if (d+f) % 2:
                        continue
                    X = (c-k, (d+e)//2, (p+abs(l))//2)
                    Y = (a-k, (d+f)//2, (p+abs(m))//2)
                    for i, t in enumerate(signbin(o)):
                        key = (k, min(a,c), max(a,c), p, *sorted([X,Y]),
                               2+k+(p-abs(o))//2, a+c-3*k-1+d+e+f+i)
                        z[key] += weight*w*x*y*t*Q(2)**(k-1-a-c)
    return {i: v for i, v in z.items() if v}


@cache
def product_integral(k, a, c, p, X, Y, n):
    """One product of arc moments for each radial power delta^(2j)."""
    rad = radial(k, a, c, p, n)
    out = [0]*(n+1)
    r, l, h = X
    u, m, g = Y
    for j in range(n+1):
        if not rad[j]:
            continue
        row = conv(beta(l, r+j, h, n-j), beta(m, u+j, g, n-j), n-j)
        for i, v in enumerate(row):
            out[i+j] += v*rad[j]
    return out


def in_T(n):
    z = [defaultdict(int) for _ in range(3)]
    for (k, a, c, p, X, Y, h, s), wt in combine().items():
        f = product_integral(k, a, c, p, X, Y, n+2)
        r = conv(f, [(-1)**i*v for i, v in enumerate(binomial(h, n+2))], n+2)
        for i, v in enumerate(r):
            if s+2*i <= 2*n-k-1:
                z[k][s+2*i] += wt*v
    return [{i: v for i, v in row.items() if v} for row in z]


def evaluate(n):
    """Return {j: [ε^0] V_j} through b^(2n), raw single ABAB pairing."""
    if type(n) is not int or n < 2:
        raise ValueError("expected an integer n >= 2")
    terms = in_T(n)
    # Taylor coefficients of T/b and its inverse in b².
    t = [Q(1, 2)]
    for i in range(1, n+3):
        t.append(-sum(t[j]*t[i-1-j] for j in range(i))/(2*(2*i+1)))
    inv = [2]
    for i in range(1, n+3):
        inv.append(-2*sum(t[j]*inv[i-j] for j in range(1, i+1)))
    series = {0: [1]+[0]*(n+2)}
    for j in range(1, 2*n):
        series[j] = conv(series[j-1], t, n+2)
    for j in range(1, 8):
        series[-j] = conv(series[1-j], inv, n+2)
    out = defaultdict(int)
    for k, row in enumerate(terms):
        for j, c in row.items():
            if (j+k+1) % 2 or j+k+1 < -4:
                raise ArithmeticError("unexpected Laurent degree")
            offset = (j+k+1)//2
            for i in range(max(offset, 2), n+1):
                out[i] += series[j][i-offset]*c*factorial(2*i-k-1)
    if set(out) != set(range(2, n+1)):
        raise ArithmeticError("incomplete output")
    return dict(sorted(out.items()))
