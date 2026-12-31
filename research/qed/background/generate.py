"""Generate JSON input to a six-denominator vacuum integral reduction."""

import argparse
import json
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from pathlib import Path

import angular
from integrand import dressed, edge


ROUTES = {'AA': (1,0), 'AABB': (1,0,2,0), 'ABAB': (1,3,2,0), 'ABBA': (0,2,0,1)}


def half_dot(i,j):
    """Expand 2 (k_i . k_j) in the D basis. -1 means the constant term."""
    yield -1,-2
    xor = i^j
    if xor==3:
        yield i^1,1
        yield j^1,1
        yield 4,-1
        yield 5,-1
    else:
        yield i,1
        yield j,1
        if xor:
            yield 3+xor,-1


@lru_cache(maxsize=3000)
def expand(dots):
    """Expansion of a product of twice-dots in positive D powers."""
    if not dots:
        return {(0,)*6: 1}
    out = defaultdict(int)
    for indices,c in expand(dots[:-1]).items():
        for i,k in half_dot(*dots[-1]):
            deg = indices
            if i>=0:
                deg = indices[:i]+(indices[i]+1,)+indices[i+1:]
            out[deg] += k*c
    return {k:v for k,v in out.items() if v}


def route(table, labels):
    out = defaultdict(int)
    routing = ROUTES[labels]
    for (dim,powers,dots), coeff in table.items():
        den = [0,0,0,0,1,int(labels!='AA')]
        for i,power in zip(routing,powers):
            den[i] += power
        free, marked = [], []
        for i,j,h in dots:
            sign, (a,b,u) = edge(routing[i],routing[j],h)
            coeff *= sign
            if u:
                marked.append((a,b,u))
            else:
                free.append((a,b))
        if coeff:
            out[dim,tuple(den),tuple(sorted(free)),tuple(sorted(marked))] += coeff
    return {k:v for k,v in out.items() if v}


def project(table, labels, order):
    """Sum before expanding dots. Keep a single common integer denominator."""
    grouped = defaultdict(tuple)
    # At most len(labels)/2 original dots plus one per field insertion.
    binary = 2**(len(labels)//2+order)
    for (dim,den,free,marked), coeff in route(table,labels).items():
        for extra,poly in angular.average(marked, order).items():
            dots = tuple(sorted(extra+free))
            c = coeff*binary/2**len(dots)
            if c.denominator != 1:
                raise ArithmeticError("unexpected dyadic denominator")
            key = den,dots
            grouped[key] = angular.plus(grouped[key], (0,)*dim+angular.scale(poly,int(c)))
    totals = defaultdict(tuple)
    for (den,dots),poly in grouped.items():
        if poly:
            for inc,mult in expand(dots).items():
                key = tuple(x-y for x,y in zip(den,inc))
                totals[key] = angular.plus(totals[key], angular.scale(poly,mult))
    common = angular.scale(angular.denominator(order),binary)
    for powers,num in sorted(totals.items()):
        if num:
            (num,), den = angular.cancel([num],common,order)
            yield {'powers': list(powers), 'num': list(num), 'den': list(den)}


def generate(n, labels=('AABB','ABAB')):
    if n < 0:
        raise ValueError("expected nonnegative z exponent")
    return {s:list(project(dressed(s,2*n),s,2*n)) for s in labels}


def encode(data):
    sections = []
    for label,terms in data.items():
        lines = [json.dumps(term,separators=(',',':')) for term in terms]
        sections.append('  '+json.dumps(label)+': [\n    '+',\n    '.join(lines)+'\n  ]')
    return '{\n'+',\n'.join(sections)+'\n}\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,help='z exponent; rows are for b^(2n), b=ef/m²')
    parser.add_argument('file',type=Path)
    args = parser.parse_args()
    data = generate(args.n)
    args.file.write_text(encode(data))
    print({s:len(t) for s,t in data.items()})
