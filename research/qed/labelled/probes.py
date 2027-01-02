"""Overdetermine the two quartic couplings from several external states.

On four-dimensional states the local quartic is α X² + β Y² with X = F·F
and Y = F·*F in Minkowski signature. Each probe measures one fixed linear
combination. Its coefficients are computed here from momenta and
polarisations, or from the matrix of a constant field. Nothing is fitted
to the integrated values.
"""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sys

import diagrams
from quartic import distinct, rat, read
from rational import Rat, ZERO

# Euclidean components. Entries are dyadic, so complex arithmetic is exact.
# The helicity frame of the README with the factors 1/sqrt(2) moved around.
# Each beam and polarisation occurs twice, so no projection changes.
BEAMS = ((0,0,1,1j), (0,0,.5,-.5j))
HELICITIES = ((1,-1j,0,0), (.5,.5j,0,0))

# Components along x, z, i*time of the right-angle momenta, which sum to
# zero. The polarisation is the unit vector along y.
RAYS = ((0,1,1),(1,0,-1),(-1,0,-1),(0,-1,1))

CHANNELS = ("AABB","ABAB")

# Skew blocks (F_12, F_34) of the constant fields: self-dual and magnetic.
FIELDS = {"rank 4":(1,1), "rank 2":(1,0)}


def wedge(k, e):
    return [[1j*(k[a]*e[b]-k[b]*e[a]) for b in range(4)] for a in range(4)]


def products(f, g):
    """F·G and the Euclidean F·*G."""
    dual = sum(s*(f[0][a]*g[b][c]+f[b][c]*g[0][a])
               for s,a,b,c in ((1,1,2,3),(-1,2,1,3),(1,3,1,2)))
    return sum(f[a][b]*g[a][b] for a in range(4) for b in range(4)), 2*dual


def exact(z):
    z = complex(z)
    if z.imag or not z.real.is_integer():
        raise ArithmeticError("expected an integer projection")
    return int(z.real)


def projection(waves):
    """Coefficient of t0 t1 t2 t3 in X² and Y² at F = sum t_i F_i.

    Each of the three matchings occurs eight times. Y² changes sign when
    continued from the Euclidean dual.
    """
    w = [wedge(k,e) for k,e in waves]
    x,y = zip(*([u*v for u,v in zip(products(w[0],w[i]),products(w[j],w[k]))]
                for i,j,k in ((1,2,3),(2,1,3),(3,1,2))))
    return exact(8*sum(x)), exact(-8*sum(y))


def helicity(pol):
    momenta = BEAMS + tuple(tuple(-x for x in k) for k in BEAMS)
    return projection([(k,HELICITIES[j]) for k,j in zip(momenta,pol)])


def constant(a, b):
    """Row of a background coefficient at F_12=a, F_34=b.

    The logarithm is rooted at one of four photon vertices. Its b^4 term is
    thus four times the quartic that the labelled sums polarise.
    """
    f = ((0,a,0,0),(-a,0,0,0),(0,0,0,b),(0,0,-b,0))
    x,y = products(f,f)
    return exact(4*x*x), exact(-4*y*y)


def pairings():
    """Count adjacent and crossed matchings of four points on a circle."""
    crossed = sum((a-c)*(a-d)*(b-c)*(b-d)<0 for (a,b),(c,d) in
                  (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))))
    return {"AABB":3-crossed,"ABAB":crossed}


ROWS = {"plus":helicity(diagrams.PLUS), "mixed":helicity(diagrams.MIXED),
        "normal":projection([((x,0,z,1j*t),(0,1,0,0)) for x,z,t in RAYS]),
        **{name:constant(*blocks) for name,blocks in FIELDS.items()}}


def masters(claim, weight=None):
    weight = weight or dict.fromkeys(CHANNELS,1)
    if set(claim) != set(CHANNELS):
        raise ValueError("missing channel")
    return {ch:[rat(claim[ch]["masters"][m])*weight[ch] for m in "TMN"] for ch in CHANNELS}


def background(stem):
    path = Path(__file__).resolve().parents[1]/"masters"/(stem+".first.json")
    return json.loads(path.read_text(),object_pairs_hook=distinct)


def saved():
    labelled = {name:masters(read(stem+".first.json"))
                for name,stem in (("plus","z2"),("mixed","mixed"),("normal","normal"))}
    fields = {name:masters(background(stem),pairings())
              for name,stem in (("rank 4","z2"),("rank 2","plane"))}
    return labelled | fields


def relation(u, v, w):
    """Express row w in terms of independent rows u and v."""
    det = u[0]*v[1]-u[1]*v[0]
    return Fraction(w[0]*v[1]-w[1]*v[0],det), Fraction(u[0]*w[1]-u[1]*w[0],det)


def consistent(values, rows=ROWS):
    """Two couplings must explain every probe, per channel and master."""
    count = 0
    for names in combinations(values,3):
        a,b,c = (rows[n] for n in names)
        cross = [p[0]*q[1]-p[1]*q[0] for p,q in ((b,c),(c,a),(a,b))]
        if not any(cross):
            raise ArithmeticError("the probes see a single coupling")
        for ch in CHANNELS:
            for triple in zip(*(values[n][ch] for n in names)):
                count += 1
                if sum((x*y for x,y in zip(triple,cross)),ZERO):
                    raise ArithmeticError(f"{', '.join(names)} disagree in {ch}")
    return count


def rejected(values, rows=ROWS):
    try:
        consistent(values,rows)
    except ArithmeticError:
        return True
    return False


def changed(values, name, channel, f):
    out = dict(values)
    out[name] = dict(values[name], **{channel:f(values[name][channel])})
    return out


def check(values=None):
    values = values or saved()
    count = consistent(values)
    wrong = {"one matching left out": dict(ROWS,normal=(160,0)),
             "Euclidean sign of Y²": dict(ROWS,mixed=(ROWS["mixed"][0],-ROWS["mixed"][1])),
             "self-dual invariants in one plane": {**ROWS,"rank 2":ROWS["rank 4"]},
             "labelled root in the background": {**ROWS,"rank 2":(4,0)}}
    for name,rows in wrong.items():
        if not rejected(values,rows):
            raise ArithmeticError(f"{name} escaped the comparison")
    for name in values:
        for ch in CHANNELS:
            for j in range(3):
                bump = changed(values,name,ch,lambda v: [x+Rat(int(i==j)) for i,x in enumerate(v)])
                if not rejected(bump):
                    raise ArithmeticError("changed master escaped the comparison")
            if not rejected(changed(values,name,ch,lambda v: [x*-1 for x in v])):
                raise ArithmeticError("wrong sign in one channel escaped the comparison")
    fields, half = list(FIELDS), rat({"num":[1],"den":[2]})
    scaled = {
        "one factor on all labelled sums": {n:2 for n in values if n not in fields},
        "rank of the field used as tr 1": {"rank 2":half},
        "one adjacent pairing": {n:{"AABB":half,"ABAB":1} for n in fields},
        "adjacent weight on the crossed diagram": {n:{"AABB":1,"ABAB":2} for n in fields}}
    for name,weights in scaled.items():
        bad = dict(values)
        for key,w in weights.items():
            bad[key] = {ch:[x*(w[ch] if isinstance(w,dict) else w) for x in values[key][ch]]
                        for ch in CHANNELS}
        if not rejected(bad):
            raise ArithmeticError(f"{name} escaped the comparison")
    for name in values:
        print("{:>7} = {} α {:+} β".format(name,*ROWS[name]))
    print(f"{count} equations over Q(d) hold, changed inputs rejected")
    print("five probes, two couplings: three independent equations per channel and master")


if __name__ == "__main__":
    if sys.argv[1:]:
        sys.exit("usage: probes.py")
    check()
