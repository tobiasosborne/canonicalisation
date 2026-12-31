"""Exact Q(epsilon) with denominators stored as linear factors."""
from fractions import Fraction as Q
from math import gcd


def linear(p, a, b):
    if b == 0:
        return [x*a for x in p]
    if not p:
        return []
    return [p[0]*a]+[x*a+y*b for x, y in zip(p[1:], p)]+[p[-1]*b]


def align(num, scale, extra):
    p = num if scale == 1 else [x*scale for x in num]
    for (a, b), n in extra.items():
        for _ in range(n):
            p = linear(p, a, b)
    return p


class F:
    """Immutable by convention. Polynomial coefficients run from low to high."""
    __slots__ = ("num", "scale", "poles")

    def __init__(self, num, scale=1, poles=None):
        self.num = num
        self.scale = scale
        self.poles = {} if poles is None else poles

    def __bool__(self):
        return bool(self.num)

    def times(self, a, b=0):
        """Multiply by a + b epsilon."""
        if not self or (a == 0 and b == 0):
            return ZERO
        if b:
            g = gcd(a, b)
            if b < 0:
                g = -g
            key = a//g, b//g
            if key in self.poles:
                d = self.poles.copy()
                d[key] -= 1
                if d[key] == 0:
                    del d[key]
                return F(self.num, self.scale, d).times(g)
        g = gcd(gcd(a, b), self.scale)
        if b == 0 and a == g:
            return F(self.num, self.scale//g, self.poles)
        return F(linear(self.num, a//g, b//g), self.scale//g, self.poles)

    def over(self, a, b=0):
        if not self:
            return ZERO
        if b == 0:
            if a == 0:
                raise ZeroDivisionError
            return F(self.num, self.scale*abs(a), self.poles).times(1 if a > 0 else -1)
        g = gcd(a, b)
        if b < 0:
            g = -g
        key = a//g, b//g
        d = self.poles.copy()
        d[key] = d.get(key, 0)+1
        return F(self.num, self.scale, d).over(g)

    def __add__(self, other):
        if not self:
            return other
        if not other:
            return self
        d = self.poles.copy()
        extra_self = {}
        extra_other = {}
        for k, v in other.poles.items():
            n = v - self.poles.get(k, 0)
            if n > 0:
                extra_self[k] = n
                d[k] = v
        for k, v in self.poles.items():
            n = v - other.poles.get(k, 0)
            if n > 0:
                extra_other[k] = n
        g = gcd(self.scale, other.scale)
        a = align(self.num, other.scale//g, extra_self)
        b = align(other.num, self.scale//g, extra_other)
        if len(a) < len(b):
            a, b = b, a
        p = [x+y for x, y in zip(a, b)] + a[len(b):]
        while p and not p[-1]:
            p.pop()
        return F(p, self.scale*(other.scale//g), d)

    def __mul__(self, other):
        if not self or not other:
            return ZERO
        p = [0]*(len(self.num)+len(other.num)-1)
        for i, x in enumerate(self.num):
            for j, y in enumerate(other.num):
                p[i+j] += x*y
        d = self.poles.copy()
        for k, v in other.poles.items():
            d[k] = d.get(k, 0)+v
        return F(p, self.scale*other.scale, d)

    def arrays(self):
        """Reduced integer numerator and denominator, in ascending degree.

        The first nonzero denominator coefficient is positive. Each linear
        divisor in poles is primitive, so division over Z suffices by Gauss.
        """
        if not self:
            return [0], [1]
        p = self.num[:]
        q = [self.scale]
        for (a,b), count in sorted(self.poles.items()):
            for _ in range(count):
                trial = p[:]
                for i in range(len(p)-1,0,-1):
                    trial[i], rem = divmod(trial[i], b)
                    if rem:
                        break
                    trial[i-1] -= trial[i]*a
                else:
                    if not trial[0]:
                        p = trial[1:]
                        continue
                q = linear(q,a,b)
        g = gcd(self.scale,*p)
        if next(x for x in q if x) < 0:
            g = -g
        return [x//g for x in p], [x//g for x in q]

    def series(self, last=0):
        if not self:
            return {}
        d = self.poles.copy()
        shift = d.pop((0, 1), 0)
        q = align([1], self.scale, d)
        answer = {}
        for n in range(shift+last+1):
            t = self.num[n] if n < len(self.num) else 0
            rem = sum(x*answer.get(n-shift-i, 0) for i, x in enumerate(q) if i)
            y = Q(t-rem, q[0])
            if y:
                answer[n-shift] = y
        return answer


ZERO = F([])
ONE = F([1])
