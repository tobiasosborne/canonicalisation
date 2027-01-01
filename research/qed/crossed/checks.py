"""Independent checks from signed momentum rows and adverse mutations."""
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path
import json

from certificate import TABLE, source, prove
from mixed_cut import mixed


@cache
def log_residue(a, b, c, h):
    """Direct logarithm expansion. No fixed bound on the negative H degree."""
    if min(a, b, c) <= 0 or h > 1:
        return 0
    if h == 1:
        return -Q(1, a-1) if b == c == 1 and a > 1 else 0
    result = 0
    r = 1-h
    for q in range(max(b, c)-1, min(r, b+c-2)+1):
        if a+q-2 >= r-1:
            result -= Q((-1)**(r+b+c)*comb(r, q)*comb(a+q-2, r-1)
                        *comb(q, b-1)*comb(b-1, b+c-2-q), r)
    return result


def four(p):
    return sum(x*4**k for k, x in enumerate(p))


def from_json(n):
    path = Path(__file__).resolve().parent.parent/'background'/f'z{n}.json'
    total = [0]*4
    for row in json.loads(path.read_text())['ABAB']:
        a, b, c, h, u, v = row['powers']
        if u > 1 or v > 1 or a+b+c+h+u+v < 8:
            raise ValueError("not a supported crossed momentum row")
        if (u, v) != (1, 1):
            continue
        weight = Q(four(row['num']), four(row['den']))
        for i, args in enumerate([(a,b,c,h), (h,b,c,a), (b,a,h,c), (c,a,h,b)]):
            total[i] += weight*log_residue(*args)
    if len(set(total)) != 1:
        raise ArithmeticError("different oriented cuts")
    return Q(3, 4)*sum(total)


def reject(call):
    try:
        call()
    except (ValueError, ArithmeticError):
        return
    raise AssertionError("accepted a mutation")


def run():
    assert log_residue(3,1,1,1) == -Q(1,2)
    assert log_residue(3,2,1,0) == -1
    assert log_residue(3,2,2,0) == 1
    assert not log_residue(4,2,2,1)
    assert mixed(2) == -Q(1728,5) and mixed(3) == -Q(34304,21)
    assert mixed(4) == -5632 and mixed(5) == -Q(319488,11)
    assert mixed(50) == Q(
        24463120922051873060230157936307732297692492027693807977561188192242367783421251265232285796153815755686959376236544,
        138875)
    for n in (2, 3, 4):
        assert from_json(n) == mixed(n)
    rows = source()
    checked = prove(rows)
    assert checked == (1608, 5, [-5, -3, -1, 1])
    print("mixed source", len(rows), "angular certificate", checked)
    mutant = dict(rows)
    key = next(k for k in rows if k[8] == 0 and k[5:8] == (0,0,0))
    mutant[key] += 1
    reject(lambda: prove(mutant))
    for index in (0, 5):
        table = list(map(list, TABLE))
        table[1][index] += 1
        reject(lambda: prove(rows, table))
    reject(lambda: mixed(1))
    reject(lambda: mixed(2.0))
    print("mixed angular sum, four orientations at n=2..4, n=50 and mutations passed")


if __name__ == '__main__':
    run()
