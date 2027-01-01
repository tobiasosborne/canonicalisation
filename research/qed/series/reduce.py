"""Dimension-shifted scalar reduction for a single loop with two photon chords.

All functions operate on exact rational functions. H denotes h+epsilon,
so h = H-epsilon and shifted dimension is 2h. Integrals use pi^(-h) per
loop, and the final values divide by Gamma(1+epsilon) per loop.
"""
from collections import defaultdict
from functools import cache
from math import factorial, prod

from moments import expand, powers
from rational import F, ONE, ZERO


@cache
def gamma(n, slope, sign=1):
    """[Gamma(n+slope*epsilon) / Gamma(1+slope*epsilon)]**sign."""
    y = ONE
    for i in range(min(n,1), max(n,1)):
        y = y.times(i,slope) if (n > 1) == (sign == 1) else y.over(i,slope)
    return y


@cache
def tad(H, a):
    return gamma(a-H, 1).over(factorial(a-1))


@cache
def sunset(H, a, b, e):
    """Two massive lines, one massless. Cancelling e=0 gives two tadpoles."""
    return (gamma(H-e,-1)*gamma(H,-1,-1)*gamma(a+b+e-2*H,2)
            *gamma(a+e-H,1)*gamma(b+e-H,1)*gamma(a+b+2*e-2*H,2,-1)
            ).over(factorial(a-1)*factorial(b-1))


@cache
def banana(H, a, c, e, f):
    """Two masses and two massless lines. Strip the common gamma ratio G."""
    return (gamma(H-e,-1)*gamma(H-f,-1)*gamma(e+f-H,1)*gamma(H,-1,-1)
            *gamma(a+c+e+f-3*H,3)*gamma(a+e+f-2*H,2)*gamma(c+e+f-2*H,2)
            *gamma(a+c+2*e+2*f-4*H,4,-1)).over(
                prod(factorial(i-1) for i in (a,c,e,f)))


def canonical_x(a,b,c,d,e,f):
    """Prefer a small f, then small sum a+d. Use only dihedral symmetry."""
    if e < f:
        a,b,c,d,e,f = b,c,d,a,f,e
    candidates = [(a,b,c,d), (d,c,b,a), (b,a,d,c), (c,d,a,b)]
    if f == e:
        candidates += [(y,z,w,x) for x,y,z,w in candidates]
    return min(candidates, key=lambda x:(x[0]+x[3],x))+(e,f)


def canonical_a(a,b,c,e,f):
    if (f,c) < (e,a):
        return c,b,a,f,e
    return a,b,c,e,f


def canonical_b(pairs):
    return tuple(sorted((max(a,b), min(a,b)) for a,b in pairs))


def accumulate(table, key, weight):
    if weight:
        if key in table:
            weight = weight+table[key]
        table[key] = weight


def assemble(sector, data, shift):
    scale, rows = data
    count = 3 if sector == "two" else 6
    terms = defaultdict(lambda: [0]*5)
    for (j,h), row in rows.items():
        if j != shift:
            continue
        for code, coeff in row.items():
            idx = powers(code,count)
            vals = tuple(i+1 for i in idx)
            if sector == "X":
                key = canonical_x(*vals)
            elif sector == "A":
                a,b,c,d,e,f = vals
                key = canonical_a(a,b+d,c,e,f)
            else:
                a,b,e = vals
                key = min(a,b),max(a,b),e
            terms[key][h] += coeff*prod(factorial(i) for i in idx)
    for key, weights in terms.items():
        y = ZERO
        for h in range(4,-1,-1):
            y = y.times(-h,-2)+ONE.times(weights[h])
        if y:
            yield key, y.over(scale)


class Table:
    """Every recursive edge lands at strictly smaller integer rank."""
    def __init__(self):
        self.by_rank = defaultdict(dict)

    def push(self, rank, key, y):
        accumulate(self.by_rank[rank], key, y)

    def rows(self):
        while self.by_rank:
            r = max(self.by_rank)
            for k, y in self.by_rank.pop(r).items():
                if y:
                    yield k, y
            assert not self.by_rank or max(self.by_rank) < r


def x_to_ab(H, inputs, adjacent, bubbles):
    table = Table()

    def insert(i, j, k, l, u, v, y):
        if not v:
            bubbles.push(i+j+k+l, (canonical_b(((i,l),(j,k))),u,0), y)
        elif not i:
            key = canonical_a(j,k,l,u,v)
            adjacent.push(key[1]+key[3], key, y)
        elif not l:
            key = canonical_a(k,j,i,u,v)
            adjacent.push(key[1]+key[3], key, y)
        else:
            key = canonical_x(i,j,k,l,u,v)
            table.push(key[0]+key[3]+key[5], key, y)

    for idx, w in inputs:
        insert(*idx,w)
    for (a,b,c,d,e,f), y in table.rows():
        y = y.over(2*H-2*f-b-c,-2)
        insert(a,b+1,c,d,e,f-1,y.times(b))
        insert(a-1,b+1,c,d,e,f,y.times(-b))
        insert(a,b,c+1,d,e,f-1,y.times(c))
        insert(a,b,c+1,d-1,e,f,y.times(-c))


class Pairwise:
    """Binary carry tree. At most one partial sum per size is kept."""
    def __init__(self):
        self.bins = {}

    def add(self, x):
        i = 0
        while i in self.bins:
            x += self.bins.pop(i)
            i += 1
        self.bins[i] = x

    def total(self):
        return sum((self.bins[i] for i in sorted(self.bins)), ZERO)


def finish_a(H, table, result):
    elementary, residual = Pairwise(), Pairwise()
    for (a,b,c,e,f), y in table.rows():
        y = y.times(a).over(2*H-2*e-a,-2)
        if e == 1:
            elementary.add(y*tad(H,a+1)*sunset(H,b,c,f))
        else:
            table.push(b+e-1, (a+1,b,c,e-1,f), y)
        if b == 1:
            residual.add(y.times(-1)*banana(H,a+1,c,e,f))
        else:
            table.push(b+e-1, (a+1,b-1,c,e,f), y.times(-1))
    result["1"] += elementary.total()
    result["G"] += residual.total()


def reduce_bubbles(H, table):
    """Lower one massive index via the 2 by 2 fixed-momentum IBP system."""
    radial = {}
    for (pairs,e,f), y in table.rows():
        if not pairs or pairs[-1] == (1,1):
            accumulate(radial, (len(pairs),e,f), y)
            continue
        rest = pairs[:-1]
        a,b = pairs[-1]
        a -= 1
        y = y.over(a)

        def insert(i,j,k,w):
            ps = rest
            if i*j == 0:
                w = w*tad(H,i+j)
            else:
                ps = canonical_b(rest+((i,j),))
            table.push(sum(x+z for x,z in ps), (ps,k,f+1), w)

        insert(a,b,e,y.times(a+2*b-2*H,2))
        insert(a,b,e+1,y.times(2*(b-a)))
        insert(a+1,b-1,e,y.times(a))
        insert(a+1,b-1,e+1,y.times(2*a))
        insert(a-1,b+1,e+1,y.times(-2*b))
    return radial


@cache
def shifted_master(H):
    """M_2(0,0) at H-epsilon in the basis (1, M_2(0,0) at 1-epsilon)."""
    if H == 1:
        return ZERO, ONE
    h = H-1
    t = tad(h,1)
    b0 = tad(h,2)
    rational, coeff = shifted_master(h)
    m1 = t*t
    out = ZERO
    co = ZERO
    for j in range(3):
        rational = (rational.times(4*(1-h-j),4) + (b0*m1).times(-4)).over(3*h+j-3,-3)
        coeff = coeff.times(4*(1-h-j),4).over(3*h+j-3,-3)
        m1 = (m1.times(2-4*(h+j),4)).over(2*h+j-1,-2)
        out += rational.times((16,8,1)[j]) + (m1*t).times((-16,-4,0)[j])
        co += coeff.times((16,8,1)[j])
    def normal(y):
        return y.over(4).over(h,-1).over(2*h-1,-2).over(2*h-1,-2)
    return normal(out), normal(co)


def finish_b(H, bubbles, result):
    radial = reduce_bubbles(H, bubbles)

    @cache
    def moment(j,e,f):
        if j == 0:
            if f == 0:
                return ZERO, ZERO, ZERO
            # 4**(-epsilon) is kept as a spurious fourth basis element.
            y = gamma(H-e,-1)*gamma(H,-1,-1)*gamma(f-H+e,1)
            power = H-e-f
            y = y.times(4**max(power,0)).over(factorial(f-1)*4**max(-power,0))
            return ZERO, ZERO, y
        if not e and not f:
            if j == 1:
                return tad(H,1)*tad(H,1), ZERO, ZERO
            return (*shifted_master(H), ZERO)
        lower = moment(j-1,e,f)
        coupling = tad(H,2).times(-2*j)
        if f:
            prev = moment(j,e,f-1)
            return tuple((x.times(e-1+f+2*j-(j+1)*H,j+1)+z*coupling).over(
                4*(f-1)-j*(4*H-6),4*j) for x,z in zip(prev,lower))
        prev = moment(j,e-1,0)
        return tuple((x.times(e-1+2*j-(j+1)*H,j+1)+z*coupling).over(
            4*(H-e)-2*j,-4) for x,z in zip(prev,lower))

    for idx, y in radial.items():
        if y:
            for label, x in zip(("1","B","spurious"), moment(*idx)):
                result[label] += x*y
    moment.cache_clear()


def integrate(sector, n, verbose=False, mixed=True):
    """Bare single-pairing integral, including Gamma normalisation only."""
    data = expand(sector,n,integrated=True)
    result = defaultdict(lambda: ZERO)
    for shift in sorted({i for i,h in data[1]}):
        H = 2+shift
        inputs = list(assemble(sector,data,shift))
        if verbose:
            print(sector,n,"shift",shift,len(inputs),"symmetry classes",flush=True)
        if sector == "two":
            for (a,b,e), y in inputs:
                result["1"] += y*sunset(H,a,b,e)
            continue
        adjacent = Table()
        bubbles = Table()
        if sector == "X":
            x_to_ab(H,inputs,adjacent,bubbles)
        elif sector == "A":
            for key, y in inputs:
                adjacent.push(key[1]+key[3],key,y)
        else:
            raise ValueError(sector)
        finish_a(H,adjacent,result)
        if sector == "X":
            if mixed:
                from mixed import reduce_mixed
                reduce_mixed(H,bubbles,result)
            else:
                finish_b(H,bubbles,result)
    return dict(result)


def show(result):
    for k, y in result.items():
        print(k,{p:str(c) for p,c in y.series().items()}, "identically zero" if not y else "")


if __name__ == "__main__":
    import sys
    for name in sys.argv[1:] or ("two","A","X"):
        show(integrate(name,2,True))
