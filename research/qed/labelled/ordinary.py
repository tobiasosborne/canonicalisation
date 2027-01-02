"""A finite ordinary-Dirac check of the unexpanded numerator.

Use basis (γ₁, iγ₂, γ₃, iγ₄, ...). All vector coordinates are integral.
There is no auxiliary mass direction and no symbolic trace reduction here.
"""

from collections import defaultdict
from fractions import Fraction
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


def direct(word,lines,external,d=6):
    """Trace divided by tr(1), with the i from each vertex included."""
    total = 0
    axes = [tuple(int(i==j) for i in range(d)) for j in range(d)]
    for choices in product(range(d),repeat=sum(v<0 for v in word)//2):
        terms = {0:prod(map(metric,choices))}
        for v,p in zip(word,lines,strict=True):
            vector = axes[choices[~v]] if v<0 else external[v]
            left = slash(terms,vector)
            # Multiply by i + slash(p). Odd blades after each site carry i.
            terms = slash(left,p)
            for mask,c in left.items():
                terms[mask] += c if mask.bit_count()%2 else -c
        total += terms[0]
    return total


P = (2,6,-3,2,5,-2)
K,L = (0,0,3,3,0,0),(0,0,2,-2,0,0)
INCOMING = (K,L,tuple(-x for x in K),tuple(-x for x in L))
CHORDS = ((2,-4,-1,3,1,-3),(-4,-2,2,1,-3,2))


def momenta(word,incoming=INCOMING,p=P):
    """Route directly by adding incoming momenta, with no corner table."""
    pending,lines = set(),[]
    for v in word:
        if v < 0:
            s = -1 if v in pending else 1
            q = CHORDS[~v]
            pending.add(v)
        else:
            s,q = 1,incoming[v]
        p = tuple(x+s*y for x,y in zip(p,q))
        lines.append(p)

    return lines


def check(word,terms,pol,d=6):
    # tr(1)=4 cancels the 2*2 from the two doubled f vectors.
    e,f = (1,-1),(1,1)
    lines = momenta(word,p=P[:d])

    def dot(i,j):
        a,b = lines[i], lines[j] if j < 8 else (e,f)[j-8]
        val = sum(metric(h)*x*y for h,(x,y) in enumerate(zip(a,b)))
        if j == 9:
            if val%2:
                raise ValueError("nonintegral transverse dot")
            return val//2
        return val + int(j < 8)

    scalar = sum(c*d**n*prod(dot(i,j) for i,j in pairs) for (n,pairs),c in terms.items())
    if direct(word,lines,tuple((e,f)[j] for j in pol),d) != scalar:
        raise ArithmeticError(f"ordinary Clifford trace mismatch on {word}, d={d}")

def ward():
    """Contract leg 0 and keep the nonzero boundary difference at fixed p."""
    external = (K,(1,1),(1,-1),(1,1))

    def amplitude(word,p):
        lines = momenta(word,p=p)
        den = prod(1+sum(metric(j)*x*x for j,x in enumerate(q)) for q in lines)
        return Fraction(direct(word,lines,external),den)

    shifted = tuple(x+y for x,y in zip(P,K))
    for base in ((1,2,3),(-1,1,2,-1,3),(-1,1,-1,2,-2,3,-2),(-1,1,-2,2,-1,3,-2)):
        insertions = [amplitude(base[:i]+(0,)+base[i:],P) for i in range(1,len(base)+1)]
        diff = amplitude(base,P)-amplitude(base,shifted)
        if not diff or sum(insertions) != diff or sum(insertions[:-1]) == diff:
            raise ArithmeticError(f"Ward telescope failed on {base}")
