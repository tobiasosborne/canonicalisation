"""Finite modes of the physical ABAB trace before photon integration."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'series'))
from kernel import spin_routes, minors
sys.path.pop(0)


@cache
def modes():
    """(Wick rank, powers of u,v, four signed frequencies) -> weight."""
    out = defaultdict(int)
    for (blocks, pairs), freq in spin_routes("X").items():
        if blocks:
            continue
        t = {(s, 0, 0): Q(c, 2**len(pairs)) for s, c in freq.items()}
        for i, j, charge in pairs:
            more = defaultdict(int)
            others = [k for k in range(4) if k not in (i, j)]
            for (s, a, b), c in t.items():
                for w, g, sel in minors("X", (i, j)):
                    for sig in product((1, -1), repeat=2):
                        f = Q(c*w*charge**g, 4)
                        d = list(s)
                        for k, q in zip(others, sig):
                            d[k] += q
                            if k not in sel:
                                f *= q
                        more[tuple(d), a+(4 not in sel), b+(5 not in sel)] += f
            t = more
        for ((a, b, c, d), u, v), w in t.items():
            angles = (a+b+c+d, a-b-c+d, a+b-c-d, a-b+c-d)
            if any(j % 2 for j in angles):
                raise ValueError("half-integral frequency")
            out[len(pairs), u, v, *(j//2 for j in angles)] += w
    return {i: v for i, v in out.items() if v}
