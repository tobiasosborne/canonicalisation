"""Equal-field specialization of the two-plane sunset through order epsilon.

Generate all z^n coefficients in a batch, including the bare Laurent term
needed when the sunset multiplies a further mass counterterm.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import factorial, lcm

from sunset import h, order


def sums(length):
    """Integer coefficient vectors of S_m = u^m + v^m in k = uv."""
    out = [[2], [1]]
    for m in range(2, length+1):
        a = out[-1]+[0]*(1-m%2)
        for j, t in enumerate(out[-2]):
            a[j+1] -= t
        out.append(a)
    return out


def solve(rhs, s):
    """Divide by V = (S-1)/(k q^2). Each V_n = h_(n+1) S_(2n+1).

    One common denominator per polynomial keeps the inner products integral.
    All entries of rhs[n] and the result are in ascending k degree, 0..n.
    """
    rows, den = [], []
    for n, b in enumerate(rhs):
        scale = lcm(*(x.denominator for x in b),
                    *(h(i+1).denominator*den[n-i] for i in range(1, n+1)))
        a = [x.numerator*(scale//x.denominator) for x in b]
        for i in range(1, n+1):
            c = h(i+1)
            factor = c.numerator*(scale//(c.denominator*den[n-i]))
            for j, v in enumerate(s[2*i+1]):
                t = factor*v
                for l, w in enumerate(rows[n-i]):
                    a[j+l] -= t*w
        # V_0 = 1/3. Normalize before reusing this row.
        row = [F(3*x, scale) for x in a]
        d = lcm(*(x.denominator for x in row))
        den.append(d)
        rows.append([x.numerator*(d//x.denominator) for x in row])
    return [[F(x, d) for x in row] for row, d in zip(rows, den)]


def averages(n, harmonic):
    """Return means of L,G and endpoint-subtracted means of S, S log k, SL, SG."""
    s = sums(2*n+4)
    # log S = sum h_i (1-S_(2i)) q^(2i) / (2i).
    rhs = [[-h(i)*v/(2*i) for v in s[2*i][1:]] for i in range(1, n+3)]
    ell = solve(rhs, s)
    g_minus_l = solve([q[1:] for q in ell[1:]], s)
    # beta[j] = integral_0^1 k^j du.
    beta = [F(factorial(i)**2, factorial(2*i+1)) for i in range(n+1)]

    def mean(a):
        return sum(x*y for x, y in zip(a, beta))

    out = []
    for i in range(n+1):
        g = [a+b for a, b in zip(ell[i], g_minus_l[i])]
        sl = mean(ell[i][1:]) + (mean(rhs[i-1]) if i else 0)
        sg = mean(g[1:]) + sl
        avg_s = h(i)/i if i else F(0)
        log_s = -avg_s*(harmonic[2*i]+F(1, 2*i)) if i else F(0)
        out.append((mean(ell[i]), mean(g), avg_s, log_s, sl, sg))
    return out


def batch(limit):
    """Map n=2..limit to (one[0..2], bare[-1..1], renormalized finite)."""
    order(limit, 0, 0)
    harmonic, second = [F(0)], [F(0)]
    for i in range(1, 2*limit+1):
        harmonic.append(harmonic[-1] + F(1, i))
        second.append(second[-1] + F(1, i*i))
    avg = averages(limit, harmonic)
    result = {}
    for n in range(2, limit+1):
        p = 2*n-2
        # Integrate the part regular at k=0, first w, then u.
        reg0 = reg1 = F(0)
        for i in range(n+1):
            d = (1-2*i)*h(i)
            hh = d + int(i == 1)
            dh = (1-i)*hh
            f, t = 4*p*hh+2*dh, 8*p*h(i)+4*d
            _, _, s, slog, sl, sg = avg[n-i]
            reg0 += f*s
            reg1 += f*(slog+sl) + ((8-2*p)*hh-2*dh)*s - (2*hh-2*dh)*sg
            if i < n:
                ell, g = avg[n-i-1][:2]
                reg1 += -t*ell + (8*h(i)-4*d)*g
            if i == n-1:
                reg0 -= t
                reg1 += 2*t-16*h(i)
        # Reinsert the exact endpoint and the radial gamma factor.
        c = (1-2*n)*h(n)
        b0 = 6*p*c
        b1 = (14+3*p)*c + reg0
        b2 = (7+F(7*p, 2))*c + reg1
        H, H2 = harmonic[p-1], second[p-1]
        fac = F(factorial(p-1), 4**n)
        one = (fac*c, fac*c*H, fac*c*(H*H-H2)/2)
        bare = tuple(-fac*v/4 for v in
                     (b0, b1+2*H*b0, b2+2*H*b1+2*(H*H-H2)*b0))
        if bare[0]+3*p*one[0]/2:
            raise ArithmeticError(f"uncancelled pole at n={n}")
        finite = bare[1]+p*one[0]*(4+3*harmonic[p])/2
        result[n] = one, bare, finite
    return result


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int, nargs="?", default=50)
    n = cli.parse_args().n
    one, bare, finite = batch(n)[n]
    print(f"z^{n}, one[0..2]", *one)
    print("bare[-1..1]", *bare)
    print("renormalized finite", finite)
