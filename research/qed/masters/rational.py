"""Small exact field Q(d). Polynomials are integer tuples in ascending degree."""
from functools import lru_cache
from math import gcd


def trim(p):
    p = tuple(p)
    n = len(p)
    while n and p[n-1] == 0:
        n -= 1
    return p[:n]


def add(p, q):
    if len(p) > len(q):
        p, q = q, p
    return trim(tuple(a+b for a, b in zip(p, q)) + q[len(p):])


def mul(p, q):
    if not p or not q:
        return ()
    if len(p) > len(q):
        p, q = q, p
    if len(p) == 1:
        return q if p[0] == 1 else tuple(p[0]*b for b in q)
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i+j] += a*b
    return tuple(out)


def divexact(p, q):
    if len(q) == 1:
        return p if q[0] == 1 else tuple(a//q[0] for a in p)
    r = list(p)
    out = [0]*(len(p)-len(q)+1)
    for i in reversed(range(len(out))):
        out[i], rem = divmod(r[i+len(q)-1], q[-1])
        if rem:
            raise ArithmeticError("nonintegral quotient")
        for j, b in enumerate(q):
            r[i+j] -= out[i]*b
    if any(r):
        raise ArithmeticError("nonzero remainder")
    return tuple(out)


def primitive(p):
    return divexact(p, (gcd(*p) * (1 if p[-1] > 0 else -1),))


@lru_cache(maxsize=16384)
def common(p, q):
    """Primitive gcd over Q by pseudo-remainders, including common content."""
    if len(p) > len(q):
        p, q = q, p
    if len(p) == 1:
        return (gcd(*p, *q),)
    content = gcd(*p, *q)
    p, q = primitive(p), primitive(q)
    while len(p) > 1:
        while len(q) >= len(p):
            x, y = p[-1], q[-1]
            k = gcd(x, y)
            q = trim(a*(x//k) - b*(y//k) for a, b in zip(q, (0,)*(len(q)-len(p)) + p))
        if not q:
            return mul((content,), p)
        p, q = primitive(q), p
    return (content,)


class Rat:
    __slots__ = ('num', 'den')

    def __init__(self, num, den=(1,)):
        p = trim((num,) if type(num) is int else num)
        q = trim((den,) if type(den) is int else den)
        if not q:
            raise ZeroDivisionError("zero polynomial")
        if not p:
            self.num, self.den = (), (1,)
        else:
            c = common(p, q) if q != (1,) else (1,)
            if q[-1] < 0:
                c = tuple(-x for x in c)
            self.num, self.den = divexact(p, c), divexact(q, c)

    def json(self):
        return dict(num=list(self.num or (0,)), den=list(self.den))

    def __repr__(self):
        return f'{self.num}/{self.den}'

    def __bool__(self):
        return bool(self.num)

    def __eq__(self, other):
        if type(other) is int:
            other = Rat(other)
        return isinstance(other, Rat) and self.num == other.num and self.den == other.den

    def __add__(self, other):
        if type(other) is int:
            other = Rat(other)
        if not other:
            return self
        if not self:
            return other
        if self.den == other.den:
            return Rat(add(self.num, other.num), self.den)
        c = common(self.den, other.den)
        p, q = divexact(self.den, c), divexact(other.den, c)
        return Rat(add(mul(self.num, q), mul(other.num, p)), mul(p, other.den))

    __radd__ = __add__

    def __neg__(self):
        return Rat(tuple(-a for a in self.num), self.den)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if type(other) is int:
            return Rat(mul(self.num, (other,)), self.den)
        if not self or not other:
            return ZERO
        return Rat(mul(self.num, other.num), mul(self.den, other.den))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is int:
            return Rat(self.num, mul(self.den, (other,)))
        return Rat(mul(self.num, other.den), mul(self.den, other.num))

    def __rtruediv__(self, other):
        return Rat(other) / self


ZERO, ONE, d = Rat(0), Rat(1), Rat((0, 1))
