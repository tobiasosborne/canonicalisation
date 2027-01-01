"""Non-forward transverse probe of the scalar quartic invariant.

Four equal linear polarisations normal to a 90 degree scattering plane.
All four momenta scale together. The dual invariant vanishes. The word
inventory, trace recursion, tensor solver and scalar reduction are those
of check.py. The Taylor expansion and the angular average are not.
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from hashlib import sha256
import json
import os
from pathlib import Path

import diagrams as D
import probes
import project as P
from check import integrate, require, rows
from probes import RAYS
from quartic import INPUT, rat, read
from rational import add, mul, divexact
from reduce import reduce_terms
from evaluate import result
from ordinary import direct, momenta


# Index of the common polarisation in the trace. Legs 03 and 12 are the
# pairs with the same time direction.
PARALLEL = (2,2,2,2)


def route(word):
    """Loop momentum and the set of external momenta already absorbed."""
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
    """S_a · S_b for two partial sums of the external momenta."""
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
    """(product D)^{-1} product (1 + (2t P·S + t² S²)/D)^{-1} through t⁴."""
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


def sample(word,trace):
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
    sample(word,trace)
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


def lower(k):
    """The two saved helicity sums predict this one."""
    saved = read("lower.json")
    u,v = (probes.ROWS[name] for name in ("plus","mixed"))
    a,b = probes.relation(u,v,probes.ROWS["normal"])
    # lower.json is divided by 128*4^k and 64*4^k.
    plus,mixed = (rat(saved[name]["UV"[k]]) for name in ("plus","mixed"))
    return (plus*(128*4**k))*P.Rat(a.numerator,a.denominator) + (
        mixed*(64*4**k))*P.Rat(b.numerator,b.denominator)


def controls(k):
    """All directed lower-loop words against the symmetry sum."""
    literal,grouped = P.empty(),P.empty()
    jets = {w:soft(w,(0,1,2)) for w in D.words(4,k)}
    for w,jet in jets.items():
        P.collect(literal,jet,1,k,average)
    # MIXED has exactly the required 03|12 partition.
    for w,n in D.batches(k,D.MIXED):
        P.collect(grouped,jets[w],n,k,average)
    for r in range(3):
        value,count = integrate(grouped[r],k)
        require(value == integrate(literal[r],k)[0], "literal sum mismatch")
        require(value == (lower(k) if r == 2 else P.ZERO), "non-forward lower mismatch")
        print(f"L={k+1} order {2*r}, {count} scalar rows, literal sum and helicities agree",flush=True)
    if not k:
        # The symmetries of the all-plus frame include exchanges of the two
        # kinds of pair. They do not preserve these momentum products.
        bad = P.empty()
        for w,n in D.batches(k,D.PLUS):
            P.collect(bad,jets[w],n,k,average)
        require(integrate(bad[2],k)[0] != lower(k), "wrong symmetry group escaped")


def part(batch):
    """Sum some representatives. Every entry is an integer polynomial."""
    groups = {ch:P.empty() for ch in probes.CHANNELS}
    counts = Counter()
    for w,n in batch:
        ch = D.channel(w)
        jet = soft(w,(0,1,2))
        counts[ch] += len(jet)
        P.collect(groups[ch],jet,n,2,average)
    return groups,counts


def three(jobs):
    groups = {ch:P.empty() for ch in probes.CHANNELS}
    counts = Counter()
    batches = list(D.batches(2,D.MIXED))
    with ProcessPoolExecutor(jobs) as pool:
        for some,more in pool.map(part,(batches[i::jobs] for i in range(jobs))):
            counts += more
            for ch in groups:
                for ours,theirs in zip(groups[ch],some[ch]):
                    for total,table in zip(ours,theirs):
                        for key,poly in table.items():
                            total[key] = P.add(total[key],poly)
    inputs,claims = {},{}
    for ch,tables in groups.items():
        print(f"{ch} {counts[ch]} Taylor terms")
        for r,t in enumerate(tables):
            raw = rows(t)
            print(f"  order {2*r}, {len(raw)} scalar rows",flush=True)
            if r < 2:
                require(not any(reduce_terms(raw)), f"order {2*r} survived in {ch}")
            else:
                inputs[ch],claims[ch] = raw,json.loads(json.dumps(result(raw,0)))
    return inputs,claims


def encode(obj):
    return json.dumps(obj,separators=(",",":"))+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick",action="store_true",help="use the saved three-loop claim")
    mode.add_argument("--emit",type=Path,help="directory for normal.json and its claim")
    parser.add_argument("--jobs",type=int,default=min(4,os.cpu_count() or 1),
                        help="processes for the three-loop sum, each up to 450 MB")
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("expected at least one process")
    files = ("normal.json","normal.first.json")
    if options.emit and any((options.emit/f).exists() for f in files):
        parser.error("--emit does not overwrite an earlier result")
    print("--- normal ---")
    for k in range(2):
        controls(k)
    if not options.quick:
        inputs,claims = three(options.jobs)
        require(claims == read("normal.first.json"), "changed master coefficients")
        digest = sha256(encode(inputs).encode()).hexdigest()
        require((INPUT/"normal.first.sha256").read_text().split() == [digest,"normal.json"],
                "changed scalar input")
        if options.emit:
            options.emit.mkdir(exist_ok=True)
            for name,obj in zip(files,(inputs,claims)):
                (options.emit/name).write_text(encode(obj))
    probes.check()
    print("right-angle checks passed")


if __name__ == "__main__":
    main()
