"""Independent on-shell matching in the single-circuit sector."""
from fractions import Fraction as Q
from math import factorial

from predictions import BLIND
from rational import ONE
from reduce import integrate, gamma

Z1 = ONE.times(-3,2).over(0,4).over(1,-2)
Z2R = ONE.times(9).over(32).over(0,1).over(0,1) + ONE.times(45).over(64).over(0,1) + ONE.times(199).over(128)


def h_coeff(n):
    """h(x) = x coth x via its Riccati equation, in x^2."""
    h = [Q(1)]
    for k in range(1,n+1):
        h.append(Q(int(k == 1) - sum(h[i]*h[k-i] for i in range(1,k)), 2*k+1))
    return h


def one(n):
    c = (1-2*n)*h_coeff(n)[n]
    return gamma(2*n-2,1).times(c.numerator).over(4**n*c.denominator)


def ds(n):
    """Spinor result of Dunne and Schubert in z units."""
    h = h_coeff(n)
    xi = [0]+[h[j]*factorial(2*j-1)/4**j for j in range(1,n)]
    return (3*sum(xi[k]*xi[n-k] for k in range(1,n)) + (2*n-3)*xi[n-1])/4


def shell(n, combined):
    """Input is the bare combined z coefficient. Output uses basis
    1, zeta(3), pi^2, pi^2 log(2), stripping -m^4 a^2/(8 pi^2).
    """
    if n < 2:
        raise ValueError("use only after subtracting vacuum and Maxwell terms")
    bare1 = one(n)
    bare2 = integrate("two",n)["1"].over(-16*4**n)
    p = 4-4*n
    mass1 = bare1.times(p,-2)
    two = (bare2 + mass1*Z1).series()
    if two != {0:ds(n)}:
        raise ArithmeticError("two-loop reference failed")
    ct = (bare2.times(p,-4)*Z1 + mass1*Z2R
          + mass1.times(p-1,-2)*Z1*Z1.over(2)).series()
    if min(ct,default=0) < -2 or any(ct.get(j,0)+x for j,x in zip((-2,-1),combined)):
        raise ArithmeticError("three-loop poles failed to cancel")
    ratio = mass1.series()[0]
    return (combined[2]+ct[0], combined[3]-3*ratio/4, -5*ratio/16, ratio/2)


if __name__ == "__main__":
    for n, rows in BLIND.items():
        bare = tuple(map(Q,rows["combined"].split()))
        print(n,"OS",*(str(x) for x in shell(n,bare)))
        try:
            shell(n,(bare[0],bare[1]+1,bare[2],bare[3]))
        except ArithmeticError:
            continue
        raise AssertionError("corrupted simple pole accepted")
