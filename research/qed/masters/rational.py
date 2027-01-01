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


def synthetic(p, a, b):
    """Quotient by a*d+b, or None unless the division is exact in Z[d]."""
    out = []
    last = 0
    for coeff in reversed(p[1:]):
        x = coeff - b*last
        if a == 1:
            last = x
        else:
            last, rem = divmod(x, a)
            if rem:
                return None
        out.append(last)
    if p[0] != b*last:
        return None
    return tuple(reversed(out))


@lru_cache(maxsize=4096)
def split(q):
    """Try frequent IBP pivots. A miss simply uses full polynomial gcd."""
    factors = []
    for k in range(65):
        for a in range(1,5):
            if q[-1] % a or gcd(a,k) != 1:
                continue
            for b in (-k,k) if k else (0,):
                if b and q[0] % b:
                    continue
                while len(q)>1:
                    rest = synthetic(q,a,b)
                    if rest is None:
                        break
                    factors.append((a,b))
                    q = rest
                if len(q)==1:
                    return factors
    return None


@lru_cache(maxsize=16384)
def common(p, q):
    """Primitive gcd over Q with common content restored."""
    if len(p) == 1 or len(q) == 1:
        return (gcd(*p, *q),)
    if p == q:
        return p if p[-1] > 0 else tuple(-x for x in p)
    content = gcd(*p, *q)
    q = primitive(q)
    factors = split(q)
    if factors is not None:
        out = (content,)
        failed = None
        for a,b in factors:
            if (a,b) == failed:
                continue
            rest = synthetic(p,a,b)
            if rest is None:
                failed = (a,b)
            else:
                p = rest
                out = mul(out,(b,a))
        return out
    p = primitive(p)
    if len(p) > len(q):
        p, q = q, p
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

    @staticmethod
    def reduced(p, q):
        """For operations preserving coprimality. Require positive leading denominator."""
        result = object.__new__(Rat)
        result.num, result.den = p, q
        return result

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
        return Rat.reduced(tuple(-a for a in self.num), self.den)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if not self or not other:
            return ZERO
        if type(other) is int:
            if other == 1:
                return self
            c = gcd(other, *self.den)
            return Rat.reduced(mul(self.num,(other//c,)), divexact(self.den,(c,)))
        g = common(self.num, other.den)
        h = common(other.num, self.den)
        return Rat.reduced(mul(divexact(self.num,g), divexact(other.num,h)),
                           mul(divexact(self.den,h), divexact(other.den,g)))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if not other:
            raise ZeroDivisionError("zero polynomial")
        if not self:
            return ZERO
        if type(other) is int:
            c = gcd(other,*self.num) * (1 if other>0 else -1)
            return Rat.reduced(divexact(self.num,(c,)), mul(self.den,(other//c,)))
        if other.num[-1] < 0:
            return (-self) * Rat.reduced(other.den, tuple(-a for a in other.num))
        return self * Rat.reduced(other.den, other.num)

    def __rtruediv__(self, other):
        return Rat(other) / self


ZERO, ONE, d = Rat(0), Rat(1), Rat((0, 1))
