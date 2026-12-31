"""Exact all-plus matching sum from outgoing dotted spinors (u,v)."""

from math import factorial


def pairing_sum(spinors):
    """Sum over distinct perfect matchings of the products of [ij]².

    Store only powers of X and Y. The total degree fixes the power of Z.
    The input may contain repeated spinors. Each position is a separate leg.
    """
    poly = {(0, 0): 1}
    degree = 0
    for u, v in spinors:
        nxt = {}
        for (i, j), coeff in poly.items():
            for key, factor in (((i+1, j), u*u), ((i, j+1), u*v), ((i, j), v*v)):
                if factor:
                    nxt[key] = nxt.get(key, 0) + coeff * factor
        poly = nxt
        degree += 1
    if degree % 2:
        return 0
    # E[X^i Y^(2j) Z^i] = i! (-1)^j (2j)!/j!
    return sum(poly.get((degree//2-j, 2*j), 0) * factorial(degree//2-j)
               * (-1)**j * (factorial(2*j) // factorial(j))
               for j in range(degree//2+1))


def labelled(spinors, coefficient):
    """Strip i, δ, e^(2n) m^(4−4n), and the same loop factors as the input.

    Includes (+i)^(2n) from differentiating outgoing waves.
    """
    n, odd = divmod(len(spinors), 2)
    if n < 2 or odd:
        raise ValueError("supply 2n outgoing spinors with n ≥ 2")
    return (-2)**n * factorial(n) * pairing_sum(spinors) * coefficient
