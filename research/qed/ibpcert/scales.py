"""Suggest a common scale. This entire program is untrusted.

For each node take the LCM of the downstream scales, times its pivot.
Take the LCM of each input denominator times its node's scale. Content
and primitive linear factors are handled separately. No row arithmetic
or master weights are needed.
"""
from functools import cache
from math import gcd, lcm
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "masters"))
from rational import mul, split, trim


@cache
def factors(p):
    p = trim(p)
    if not p:
        raise ValueError("zero pivot")
    c = gcd(*p)
    fs = {}
    if len(p) > 1:
        linear = split(tuple(x // c for x in p))
        if linear is None:
            raise ValueError(f"cannot split {p}")
        for a,b in linear:
            fs[b,a] = 1 + fs.get((b,a),0)
    return c,fs


def multiple(items):
    content, fs = 1, {}
    for c,f in items:
        content = lcm(content,c)
        for k,e in f.items():
            fs[k] = max(fs.get(k,0),e)
    return content,fs


def times(p, item):
    a,f = factors(tuple(p))
    b,g = item
    h = g.copy()
    for k,e in f.items():
        h[k] = h.get(k,0)+e
    return a*b,h


def suggest(stream):
    scales = [(1,{})]
    for line in stream:
        if line == "inputs\n":
            break
        pivot,children = json.loads(line)
        scales.append(times(pivot, multiple(scales[j] for j in children)))
    else:
        raise ValueError("missing inputs")
    c,fs = multiple(times(p,scales[j]) for p,j in map(json.loads,stream))
    out = (c,)
    for k,e in fs.items():
        for _ in range(e):
            out = mul(k,out)
    return out


if __name__ == "__main__":
    print(json.dumps(suggest(sys.stdin), separators=(',',':')))
