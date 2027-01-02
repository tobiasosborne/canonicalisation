"""Generate JSON input to a six-denominator vacuum integral reduction."""

import argparse
import json
from collections import defaultdict
from pathlib import Path
from math import lcm

import angular
import cycles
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


def reduce_dots(grouped, max_dots):
    """Expand one factor at a time, combining identical remaining products."""
    pending = [defaultdict(tuple) for _ in range(max_dots+1)]
    for (den,dots), poly in grouped.items():
        pending[len(dots)][den,dots] = poly
    grouped.clear()
    while len(pending)>1:
        current = pending.pop()
        out = pending[-1]
        for (den,dots), poly in current.items():
            if poly:
                rest = dots[:-1]
                for i,k in half_dot(*dots[-1]):
                    new = den if i<0 else den[:i]+(den[i]-1,)+den[i+1:]
                    key = new,rest
                    out[key] = angular.plus(out[key],angular.scale(poly,k))
    return {den:v for (den,_),v in pending[0].items() if v}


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


def project(table, labels, order, *, rank=4):
    """Sum before expanding dots. Keep a single common integer denominator."""
    projection = angular if order<=6 else cycles
    grouped = defaultdict(tuple)
    # At most len(labels)/2 original dots plus one per field insertion.
    max_dots = len(labels)//2+order
    routed = route(table,labels)
    multiple = lcm(*(c.denominator for c in routed.values())) * 2**max_dots
    for (dim,den,free,marked), coeff in routed.items():
        for extra,poly in projection.average(marked, order, rank).items():
            dots = tuple(sorted(extra+free))
            c, rem = divmod(coeff.numerator*multiple,coeff.denominator*2**len(dots))
            if rem:
                raise ArithmeticError("dot count exceeded its bound")
            key = den,dots
            grouped[key] = angular.plus(grouped[key], (0,)*dim+angular.scale(poly,c))
    del routed
    totals = reduce_dots(grouped,max_dots)
    common = angular.scale(projection.denominator(order, rank),multiple)
    for powers,num in sorted(totals.items()):
        if num:
            (num,), den = angular.cancel([num],common,order)
            yield {'powers': list(powers), 'num': list(num), 'den': list(den)}


def generate(n, labels=('AABB','ABAB'), *, rank=4):
    if n < 0:
        raise ValueError("expected nonnegative z exponent")
    return {s:list(project(dressed(s,2*n,rank=rank),s,2*n,rank=rank)) for s in labels}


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
    parser.add_argument('--rank',type=int,choices=(2,4),default=4,
                        help='rank of the field: 4 is self-dual (default), 2 is magnetic')
    args = parser.parse_args()
    data = generate(args.n,rank=args.rank)
    args.file.write_text(encode(data))
    print({s:len(t) for s,t in data.items()})
