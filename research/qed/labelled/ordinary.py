"""A finite ordinary-Dirac check of the unexpanded numerator.

Use basis (γ₁, iγ₂, γ₃, iγ₄, ...). All vector coordinates are integral.
There is no auxiliary mass direction and no symbolic trace reduction here.
"""

from collections import defaultdict
from functools import cache
from itertools import product
from math import prod


def metric(j):
    return 1-2*(j%2)


@cache
def right(mask,j):
    """Right multiply an increasing blade by gamma j."""
    crossings = (mask >> (j+1)).bit_count()
    square = metric(j) if mask & (1 << j) else 1
    return mask ^ (1 << j), (-1)**crossings*square


def slash(poly,vector):
    out = defaultdict(int)
    for j,x in enumerate(vector):
        if x:
            for mask,c in poly.items():
                target,s = right(mask,j)
                out[target] += c*x*s
    return out


def direct(word,lines,e,f,d,pol):
    total = 0
    axes = [tuple(int(i==j) for i in range(d)) for j in range(d)]
    for choices in product(range(d),repeat=(len(word)-4)//2):
        terms = {0:prod(map(metric,choices))}
        for v,p in zip(word,lines,strict=True):
            vector = axes[choices[~v]] if v<0 else (e,f)[pol[v]]
            left = slash(terms,vector)
            # Multiply by i + slash(p). Odd blades after each site carry i.
            terms = slash(left,p)
            for mask,c in left.items():
                terms[mask] += c if mask.bit_count()%2 else -c
        total += terms[0]
    # tr(1)=4 cancels the 2*2 from the two doubled f vectors.
    return total


def check(word,terms,pol,d=6):
    e,f = (1,-1),(1,1)  # f is doubled
    # Two distinct null momenta with nonzero dot. The shifts need not be small.
    k,l = (0,0,3,3),(0,0,2,-2)
    incoming = (k,l,tuple(-x for x in k),tuple(-x for x in l))
    chords = ((2,-4,-1,3,1,-3),(-4,-2,2,1,-3,2))
    p = (2,6,-3,2,5,-2)[:d]
    pending,lines = set(),[]
    for v in word:
        if v < 0:
            s = -1 if v in pending else 1
            q = chords[~v]
            pending.add(v)
        else:
            s,q = 1,incoming[v]+(0,0)
        p = tuple(x+s*y for x,y in zip(p,q))
        lines.append(p)

    def dot(i,j):
        a,b = lines[i], lines[j] if j < 8 else (e,f)[j-8]
        val = sum(metric(h)*x*y for h,(x,y) in enumerate(zip(a,b)))
        if j == 9:
            if val%2:
                raise ValueError("nonintegral transverse dot")
            return val//2
        return val + int(j < 8)

    scalar = sum(c*d**n*prod(dot(i,j) for i,j in pairs) for (n,pairs),c in terms.items())
    if direct(word,lines,e,f,d,pol) != scalar:
        raise ArithmeticError(f"ordinary Clifford trace mismatch on {word}, d={d}")
