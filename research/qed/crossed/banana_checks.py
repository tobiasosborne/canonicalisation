"""Low-order, normalisation and mutation checks for the separated moments."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import sys

import banana as b
from mixed_cut import mixed
from table import table

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/'series'))
from predictions import BLIND
from mixed import reduce_mixed
sys.path.pop(0)


def derivatives(moment):
    for k in range(5):
        for a in range(k+1):
            for c in range(k+1):
                for j in range(-5, 6):
                    I = moment(k, a, c, j)
                    dR = (k+2)*moment(k+1, a, c, j)
                    dP = -dR-(k+2)*moment(k+1, a+1, c, j)
                    dQ = -dR-(k+2)*moment(k+1, a, c+1, j)
                    if dR != (Q(1,2)-j)*moment(k, a, c, j-1):
                        return False
                    if dP != (j+c-k-Q(1,2))*I or dQ != (j+a-k-Q(1,2))*I:
                        return False
    return True


def scalar_oracle():
    """Compare single signed moments with the independent mixed-bubble IBP."""
    from reduce import Table, x_to_ab, ONE, ZERO
    from collections import defaultdict
    for m, a, c, j in [(0, 0, 0, 0), (0, 0, 0, 1), (1, 0, 1, 0),
                        (1, 1, 1, 1), (2, 0, 2, 2), (2, 1, 0, 2)]:
        # F=sH^j times T^r. Keep total degree > 3m.
        from itertools import product
        r = 3*m+2-a-c-j
        adj, balls = Table(), Table()
        result = defaultdict(lambda: ZERO)
        inputs = []
        for ex in product(range(r+1), repeat=3):
            if sum(ex) > r:
                continue
            t, u, v = ex
            f = r-sum(ex)
            # Original order A B H C, then photons u, v.
            idx = (t+1, u+1, j+v+1, f+1, a+1, c+1)
            inputs.append((idx, ONE.times(
                factorial(a)*factorial(c)*factorial(r)*factorial(j+v)//factorial(v))))
        x_to_ab(2+m, inputs, adj, balls)
        reduce_mixed(2+m, balls, result)
        actual = result['B'].series()
        assert min(actual, default=0) >= 0
        # sH=xy+r and T=1. The arcsine moments are
        # E[x^d p(x)^r] = (1/2)_(d+r) (1/2)_r / (d+2r)!.
        from math import comb
        def arc(d, r):
            if d+2*r < 0:
                return Q(0)
            return b.half(d+r)*b.half(r)/factorial(d+2*r)
        value = sum(comb(j, 2*l)*b.mellin(m, a, c, l)
                    *arc(j-2*l, l+c-m)*arc(j-2*l, l+a-m) for l in range(1+j//2))
        assert actual.get(0, 0) == value, (m, a, c, j, actual, value)


def run():
    assert len(b.modes()) == 232 and len(b.combine()) == 92
    assert b.mellin(0, 0, 0, 0) == 2 and b.mellin(0, 0, 0, 1) == -2
    assert b.mellin(1, 0, 0, 0) == Q(1, 6)
    assert derivatives(b.mellin)
    # A missing pole at the cut endpoint changes this moment.
    assert not derivatives(lambda *s: 0 if s == (1,0,0,0) else b.mellin(*s))
    scalar_oracle()
    data = b.evaluate(8)
    for n, result in BLIND.items():
        if n <= 8:
            assert 7*data[n]+8*mixed(n)/3 == Q(result['X'].split()[-1])
    saved = Path(__file__).with_name('coefficients.csv').read_text()
    assert saved.startswith(table(data))
    assert not saved.startswith(table({n: x/2 for n, x in data.items()}))
    assert not saved.startswith(table({**data, 6: data[6]+1}))
    print("banana derivative, scalar IBP, low-order and mutation checks passed")


if __name__ == '__main__':
    run()
