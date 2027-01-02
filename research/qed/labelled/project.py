"""Average mixed moments of two orthogonal null pairs in d dimensions."""

from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "masters"))
from rational import d, Rat, ONE, ZERO, common, mul, divexact, add


def pair(i, j):
    return (i,j) if i <= j else (j,i)


def matchings(ends):
    if not ends:
        yield ()
        return
    for j in range(1,len(ends)):
        for t in matchings(ends[1:j]+ends[j+1:]):
            yield (pair(ends[0],ends[j]),)+t


def shape(edges):
    return tuple(sorted(edges))


def trace_eq(t, j):
    """Trace slots of edge j against each other, keeping the other deltas."""
    a,b = t[j]
    rest = t[:j]+t[j+1:]
    # 0..3 label two null pairs. Additional colours are orthogonal unit axes.
    live = (a^b == 1) if max(a,b)<4 else a == b
    rhs = solve(tuple(sorted(i for p in rest for i in p)))[rest] if live else ZERO
    row = Counter()
    for i,(u,v) in enumerate(rest):
        for x,y in ((u,v),(v,u)):
            new = rest[:i]+rest[i+1:]+(pair(a,x),pair(b,y))
            row[shape(new)] += 1
    return row,rhs


@cache
def solve(ends):
    if not ends:
        return {(): ONE}
    types = sorted(set(map(shape, matchings(ends))))
    rows = []
    for t in types:
        counts,rhs = trace_eq(t,0)
        rows.append([Rat(counts[u]) + (d if u == t else ZERO) for u in types] + [rhs])
    for i,pivot in enumerate(rows):
        if not pivot[i]:
            raise ArithmeticError("missing angular pivot")
        pivot[:] = [x/pivot[i] for x in pivot]
        for j,row in enumerate(rows):
            if i != j and row[i]:
                row[:] = [x-row[i]*y for x,y in zip(row,pivot)]
    solution = {t:row[-1] for t,row in zip(types,rows)}
    # Check every possible trace, not just the chosen pivots.
    for t in types:
        for i in range(len(t)):
            counts,rhs = trace_eq(t,i)
            if d*solution[t]+sum(c*solution[u] for u,c in counts.items()) != rhs:
                raise ArithmeticError("inconsistent angular traces")
    return solution


def labels(a,b):
    return (0,)*a+(1,)*a+(2,)*b+(3,)*b


def denominator():
    den = (1,)
    for a in range(3):
        for b in range(3):
            for x in solve(labels(a,b)).values():
                den = mul(den,divexact(x.den,common(x.den,den)))
    return den


DEN = denominator()


@cache
def weights(a,b):
    ends = labels(a,b)
    solution = solve(ends)
    scale = {t:mul(x.num, divexact(DEN,x.den)) for t,x in solution.items()}
    return [(m, scale[shape(pair(ends[i],ends[j]) for i,j in m)])
            for m in matchings(tuple(range(len(ends))))]


@cache
def average(e,f,k,l):
    if len(e) != len(f) or len(k) != len(l):
        raise ValueError("unbalanced external directions")
    ends = e+f+k+l
    out = defaultdict(tuple)
    for m,c in weights(len(e),len(k)):
        key = shape(pair(ends[i],ends[j]) for i,j in m)
        out[key] = add(out[key], c)
    return {t:c for t,c in out.items() if c}


def twice_dot(i,j,extended):
    """Expand twice a dot. An extended dot includes the unit mass component."""
    if not extended:
        yield -1,-2
    if i^j == 3:
        yield i^1,1
        yield j^1,1
        yield 4,-1
        yield 5,-1
    else:
        yield i,1
        yield j,1
        if i != j:
            yield 3+(i^j),-1


MAX_DOTS = 6


def collect(table, soft, weight, k, angular=average):
    for (r,den,n,dots,e,f,ks,ls),c in soft.items():
        key = den + (int(k>0),int(k>1))
        count = len(dots)+(len(e)+len(f)+len(ks)+len(ls))//2
        multiple = c*weight*(1 << (MAX_DOTS-count))
        free = tuple((i,j,True) for i,j in dots)
        out = table[r][count]
        for extra,polynomial in angular(e,f,ks,ls).items():
            target = key,free+tuple((i,j,False) for i,j in extra)
            out[target] = add(out[target], (0,)*n+tuple(x*multiple for x in polynomial))


def empty():
    return [[defaultdict(tuple) for _ in range(MAX_DOTS+1)] for r in range(3)]


def expand(table):
    for n in range(MAX_DOTS,0,-1):
        layer = table[n-1]
        for (powers,dots),poly in table[n].items():
            if poly:
                for i,c in twice_dot(*dots[-1]):
                    new = powers if i<0 else powers[:i]+(powers[i]-1,)+powers[i+1:]
                    key = new,dots[:-1]
                    layer[key] = add(layer[key],poly if c == 1 else tuple(c*x for x in poly))
        table[n].clear()
    common_den = tuple((1 << MAX_DOTS)*x for x in DEN)
    return {p: Rat(v,common_den) for (p,_),v in table[0].items() if v}
