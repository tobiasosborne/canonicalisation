"""Non-forward transverse probe of the scalar quartic invariant.

Four equal linear polarisations normal to a 90 degree scattering plane.
All four momenta scale together. The dual invariant vanishes.
"""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
from functools import cache

import diagrams as D
import project as P
from check import integrate, require, rows
from quartic import rat, read
from rational import add, mul, divexact
from reduce import reduce_terms
from evaluate import result
from ordinary import direct, momenta


# Components along x, z, i*time. The common polarisation is along y.
# The same-side pairs are 03 and 12.
RAYS = ((0,1,1),(1,0,-1),(-1,0,-1),(0,-1,1))
PARALLEL = (2,2,2,2)


def route(word):
    prefix = 0
    for v,(mask,_,_) in zip(word,D.route(word)):
        if v >= 0:
            prefix |= 1 << v
        yield mask, prefix%15


@cache
def momentum(bits):
    return tuple(sum(r[j] for i,r in enumerate(RAYS) if bits & (1<<i)) for j in range(3))


@cache
def gram(a,b):
    x,z,t = momentum(a)
    u,v,w = momentum(b)
    return x*u+z*v-t*w


@cache
def dot(p,a,q,b):
    """1 + (P_p + t S_a) · (P_q + t S_b)."""
    out = defaultdict(int)
    out[0,(P.pair(p,q),),()] = 1
    if b:
        out[1,(),((p,b),)] += 1
    if a:
        out[1,(),((q,a),)] += 1
    out[2,(),()] += gram(a,b)
    return D.compress(out)


def expand(trace, routing):
    @cache
    def product(dots):
        if not dots:
            return {(0,(),()):1}
        i,j = dots[0]
        out = defaultdict(int)
        for (u,ds,ks),c in dot(*routing[i], *routing[j]).items():
            for (a,dt,kt),g in product(dots[1:]).items():
                if a+u <= 4:
                    out[a+u,D.plus(ds,dt),D.plus(ks,kt)] += c*g
        return D.compress(out)

    out = defaultdict(int)
    for (n,t),c in trace.items():
        e = tuple(sorted(routing[i][0] for i,j in t if j == D.LINEAR))
        for (u,ds,ks),g in product(tuple(x for x in t if x[1] < D.E)).items():
            out[u,n,ds,e,ks] += c*g
    product.cache_clear()
    return D.compress(out)


def denominators(routing):
    masks = [p for p,x in routing]
    base = tuple(masks.count(i) for i in range(4))
    out = {(0,base,()):1}
    for p,x in routing:
        if not x:
            continue
        todo = out
        out = defaultdict(int,out)
        while todo:
            layer = defaultdict(int)
            for (r,den,ks),c in todo.items():
                inc = den[:p]+(den[p]+1,)+den[p+1:]
                if r < 4:
                    layer[r+1,inc,D.plus(ks,((p,x),))] -= 2*c
                if r < 3 and gram(x,x):
                    layer[r+2,inc,ks] -= gram(x,x)*c
            for key,v in layer.items():
                out[key] += v
            todo = layer
    result = defaultdict(list)
    for (r,den,ks),c in out.items():
        if c:
            result[r].append((den,ks,c))
    return result


def ordinary(word,trace):
    # The split basis has iγ_y. Give each of the four y polarisations
    # one i, whose product is +1. Lines have integer split coordinates.
    incoming = tuple((3*x,0,3*z,3*t,0,0) for x,z,t in RAYS)
    lines = momenta(word,incoming)
    numeric = 4*direct(word,lines,((0,1),)*4)

    def scalar(t):
        value = 1
        power = 0
        for i,j in t:
            if j == D.LINEAR:
                value *= lines[i][1]
                power += 1
            else:
                value *= 1+sum((-1)**k*x*y for k,(x,y) in enumerate(zip(lines[i],lines[j])))
        return (-1)**(power//2)*value
    symbolic = sum(c*6**n*scalar(t) for (n,t),c in trace.items())
    require(numeric == symbolic, "non-forward ordinary trace mismatch")


def soft(word,orders):
    routing = tuple(route(word))
    den = denominators(routing)
    out = defaultdict(int)
    trace = D.numerator(word,PARALLEL)
    ordinary(word,trace)
    for (a,n,dots,e,ks),c in expand(trace,routing).items():
        for r in orders:
            for powers,kt,g in den[2*r-a]:
                key = r,powers,n,dots,e,(),D.plus(ks,kt),()
                out[key] += c*g
    return D.compress(out)


@cache
def axes(e,pairs):
    """Coefficient of a single external shift pairing. Each pair gets
    its own unit axis, orthogonal to the common polarisation."""
    labels = (4,)*len(e)+tuple(5+j for j in range(len(pairs)) for _ in range(2))
    ends = e + tuple(i for pair in pairs for i in pair)
    out = defaultdict(tuple)
    for m,c in axis_weights(labels):
        key = P.shape(P.pair(ends[i],ends[j]) for i,j in m)
        out[key] = add(out[key], c)
    return {t:c for t,c in out.items() if c}


@cache
def axis_weights(labels):
    sol = P.solve(labels)
    scale = {t:mul(x.num, divexact(P.DEN,x.den)) for t,x in sol.items()}
    return [(m, scale[P.shape(P.pair(labels[i],labels[j]) for i,j in m)])
            for m in P.matchings(tuple(range(len(labels))))]


def project(shifts):
    """Multilinearity restores each external momentum dot."""
    if not shifts:
        yield (),1
        return
    (p,x), *rest = shifts
    for j,(q,y) in enumerate(rest):
        v = gram(x,y)
        if v:
            for pairs,c in project(rest[:j]+rest[j+1:]):
                yield (P.pair(p,q),)+pairs,c*v


@cache
def average(e,empty,ks,other):
    if empty or other:
        raise ValueError("unexpected external slots")
    out = defaultdict(tuple)
    for pairs,v in project(ks):
        for key,c in axes(e,tuple(sorted(pairs))).items():
            out[key] = add(out[key],tuple(v*x for x in c))
    return {t:c for t,c in out.items() if c}


def run(k,emit=None):
    groups = {}
    literal = P.empty()
    if k < 2:
        for w in D.words(4,k):
            P.collect(literal,soft(w,(0,1,2)),1,k,average)
    inputs,claims = {},{}
    counts = Counter()
    # MIXED has exactly the required 03|12 partition.
    for i,(w,n) in enumerate(D.batches(k,D.MIXED)):
        ch = D.channel(w)
        if ch not in groups:
            groups[ch] = P.empty()
        terms = soft(w,(0,1,2))
        counts[ch] += len(terms)
        P.collect(groups[ch],terms,n,k,average)
        if i%10 == 9:
            print(f"L={k+1}, evaluated {i+1} representatives",flush=True)
    for ch,tables in groups.items():
        for r,t in enumerate(tables):
            if k < 2:
                val,count = integrate(t,k)
                require(val == integrate(literal[r],k)[0], "literal sum mismatch")
                if r < 2:
                    require(not val,"non-vanishing soft term")
                else:
                    inp = read("lower.json")
                    key = ("U","V")[k]
                    ref = rat(inp["plus"][key])+rat(inp["mixed"][key])
                    require(val == ref*(192*4**k),"non-forward lower mismatch")
            else:
                raw = rows(t)
                count = len(raw)
                if r < 2:
                    require(not any(reduce_terms(raw)),"non-vanishing soft term")
                else:
                    inputs[ch],claims[ch] = raw,result(raw,0)
                    p,m = (read(stem+".first.json")[ch]["masters"] for stem in ("z2","mixed"))
                    for name in "TMN":
                        v = rat(claims[ch]["masters"][name])
                        require(v == rat(p[name])*3/2+rat(m[name])*3, "non-forward mismatch")
            print(f"{ch} order {2*r}, {count} rows from {counts[ch]} total terms OK",flush=True)
    if emit and k == 2:
        emit.mkdir()
        for filename,obj in (("normal.json",inputs),("normal.first.json",claims)):
            (emit/filename).write_text(json.dumps(obj,separators=(",",":"))+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick",action="store_true")
    mode.add_argument("--emit",type=Path)
    options = parser.parse_args()
    if options.emit and options.emit.exists():
        parser.error("--emit needs a new directory")
    for k in range(2 if options.quick else 3):
        run(k,options.emit)
