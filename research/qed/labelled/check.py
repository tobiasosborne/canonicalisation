"""Leading four-photon amplitude from vacuum expansion of labelled diagrams."""

import argparse
from collections import Counter
from fractions import Fraction as Q
import json
from math import factorial
from pathlib import Path

import diagrams
import ordinary
import project
import quartic
from rational import d, Rat, ZERO
from reduce import canonical, reduce_terms, rising
from evaluate import distinct, result, series

HERE = Path(__file__).resolve().parent


def require(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


def lower(powers,k):
    """Loop measures divided by Gamma(1+epsilon), per loop."""
    a,b,c,h,u,v = powers
    if c or h or v or not k and (b or u):
        raise ValueError("unexpected denominator")
    if a <= 0 or k and b <= 0:
        return ZERO
    tad = rising(3,-1,a-3)/factorial(a-1)
    if not k:
        return tad
    return (tad*rising(a,-1,u)*rising(3,-1,b+u-3)/factorial(b-1)
            *rising(0,1,-u)/rising(a+b+u,-2,u))


def integrate(table,k):
    polys = project.expand(table)
    return sum((lower(p,k)*c for p,c in polys.items()),ZERO),len(polys)


def controls(k,pol):
    """All directed lower-loop diagrams, and independently the symmetry sum."""
    literal, grouped = project.empty(), project.empty()
    traces = {}
    for w in diagrams.words(4,k):
        trace = diagrams.numerator(w,pol)
        ordinary.check(w,trace,pol)
        traces[w] = diagrams.soft(w,trace,(0,1,2))
        project.collect(literal,traces[w],1,k)
    for w,n in diagrams.batches(k,pol):
        project.collect(grouped,traces[w],n,k)
    values = [integrate(t,k)[0] for t in literal]
    require(values[:2] == [ZERO,ZERO], "soft cancellation failed")
    for r in orders(pol):
        value,count = integrate(grouped[r],k)
        require(value == values[r], "orbit transport failed")
        print(f"L={k+1} order {2*r}, {count} scalar rows, literal sum agrees")
    if k == 0 and pol == diagrams.PLUS:
        require(values[2]/128 == (6-d)/480, "incorrect one-loop U")
        # Odd order changes sign in a batch. Blind cardinality weighting fails.
        require(integrate(grouped[1],0)[0] == Rat(8)/5, "lost transport mutation")
        bad = project.empty()
        project.collect(bad,traces[0,1,2,3],1,0)
        require(integrate(bad[0],0)[0], "missing word escaped the soft check")
    elif k == 1 and pol == diagrams.PLUS:
        window = series(values[2]/512,1)
        require(window == {-1: Q(-1,80), 0: Q(-3,320), 1: Q(671,25920)},
                "incorrect bare two-loop V")
        w = (0,-1,-1,1,2,3)
        try:
            ordinary.check(w,diagrams.numerator(w,project_mass=False),pol)
        except ArithmeticError:
            pass
        else:
            raise ArithmeticError("ordinary oracle missed a mass-direction photon")

    return values[2]/(2*external(pol)*4**k)


def external(pol):
    return 32 if pol == diagrams.MIXED else 64


def orders(pol):
    return (0,1,2) if pol == diagrams.MIXED else (0,2)


def rows(table):
    return [dict(powers=list(p), **c.json()) for p,c in sorted(project.expand(table).items())]


def compare(actual,reference,weight):
    for master in "TMN":
        q = reference[master]
        if (Rat(q["num"],q["den"])*weight).json() != actual[master]:
            raise ArithmeticError(f"mismatch on master {master}")


def three(pol):
    groups = {"AABB":project.empty(), "ABAB":project.empty()}
    sizes,counts = Counter(),Counter()
    for index,(w,n) in enumerate(diagrams.batches(2,pol)):
        if index and index%20 == 0:
            print(f"  evaluated {index} representatives",flush=True)
        ch = diagrams.channel(w)
        sizes[ch,n] += 1
        trace = diagrams.numerator(w,pol)
        ordinary.check(w,trace,pol)
        jet = diagrams.soft(w,trace,orders(pol))
        counts[ch] += len(jet)
        project.collect(groups[ch],jet,n,2)
    raw, claims = {}, {}
    if pol == diagrams.PLUS:
        reference = json.loads((HERE.parent/"masters"/"z2.first.json").read_text(),
                               object_pairs_hook=distinct)
    for ch,weight in (("AABB",2),("ABAB",1)):
        hist = [sizes[ch,n] for n in (2,4,8,16)]
        print(f"{ch} orbit histogram {hist}, {counts[ch]} Taylor terms")
        for r in orders(pol):
            terms = rows(groups[ch][r])
            orbits = len({canonical(t["powers"]) for t in terms})
            print(f"  order {2*r}, {len(terms)} scalar rows, {orbits} square orbits", flush=True)
            if r < 2:
                require(not any(reduce_terms(terms)), f"order {2*r} survived in {ch}")
            else:
                # Convert integer Laurent exponents to JSON object keys.
                raw[ch], claims[ch] = terms, json.loads(json.dumps(result(terms,0)))
                if pol == diagrams.MIXED:
                    print(ch, claims[ch]["overGammaCubed"], flush=True)
                    continue
                compare(claims[ch]["masters"],reference[ch]["masters"],weight)
                print(f"  labelled sum = {weight} x {ch} on T,M,N in Q(d)")
    if pol == diagrams.PLUS:
        try:
            compare(claims["AABB"]["masters"],reference["AABB"]["masters"],1)
        except ArithmeticError:
            pass
        else:
            raise ArithmeticError("missing adjacent weight escaped the comparison")
    return raw,claims


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--quick",action="store_true",help="use saved three-loop claims")
    mode.add_argument("--emit",type=Path,help="new directory for quartic IBP inputs and claims")
    opts = parser.parse_args()
    if opts.emit and opts.emit.exists():
        parser.error("--emit needs a new directory")
    ordinary.ward()
    lower_inputs, claims, files = {}, {}, {}
    for name,pol,stem in (("plus",diagrams.PLUS,"z2"),("mixed",diagrams.MIXED,"mixed")):
        print(f"--- {name} ---")
        for k in range(3):
            batches = list(diagrams.batches(k,pol))
            print(f"L={k+1} {sum(n for w,n in batches)} words, {len(batches)} representatives")
        lower_inputs[name] = {label:controls(k,pol).json() for k,label in enumerate(("U","V"))}
        saved = quartic.read(stem+".first.json")
        if opts.quick:
            claims[name] = saved
        else:
            raw,claims[name] = three(pol)
            require(claims[name] == saved, f"changed master coefficients for {name}")
            files[stem+".json"] = raw
            files[stem+".first.json"] = claims[name]
    require(lower_inputs == quartic.read("lower.json"), "changed lower-loop inputs")
    quartic.run(lower_inputs,claims["plus"],claims["mixed"])
    if opts.emit:
        opts.emit.mkdir()
        files["lower.json"] = lower_inputs
        for filename,obj in files.items():
            (opts.emit/filename).write_text(json.dumps(obj,separators=(",",":"))+"\n")
    print("labelled checks passed")


if __name__ == "__main__":
    main()
