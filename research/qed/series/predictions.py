"""Blind bare predictions, normalised per README. No matching inputs."""
from fractions import Fraction as Q

from reduce import integrate
from rational import ZERO


def project(output):
    """Coefficients of epsilon^-2, epsilon^-1, 1, zeta(3), with no loop factor."""
    if output.get("spurious", ZERO):
        raise ArithmeticError("uncancelled 4^(-epsilon)")
    gamma = output.get("G", ZERO)
    master = output.get("B", ZERO)
    rational = output["1"]+gamma
    a = rational.series()
    g = gamma.series()
    b = master.series()
    if min(a, default=0) < -2 or min(g, default=0) < -3 or min(b, default=0) < 0:
        raise ArithmeticError("need higher master expansions")
    return (a.get(-2,0), a.get(-1,0), a.get(0,0), 8*g.get(-3,0)+7*b.get(0,0))


def calculate(n):
    rows = {sector: project(integrate(sector,n)) for sector in ("A","X")}
    rows["combined"] = tuple(Q(2*a+x,128*4**n) for a,x in zip(rows["A"],rows["X"]))
    return rows


BLIND = {
    2: {"A": "112/5 332/15 -281026/405 512",
        "X": "-32/5 176/15 1885163/1620 -38257/40",
        "combined": "3/160 7/256 -24203/221184 2703/81920"},
    3: {"A": "-1664/21 -70688/315 -4169804/1575 2048",
        "X": "256/21 256/45 65203087/12600 -1451399/336",
        "combined": "-1/56 -727/13440 -1513777/103219200 -75143/2752512"},
    4: {"A": "2432/5 2848288/1575 -77279984/11025 8192",
        "X": "-256/5 -122624/1575 1225060117961/67737600 -61651673/4096",
        "combined": "9/320 9677/89600 5621299481/45298483200 5457191/134217728"},
    5: {"A": "-51200/11 -13797376/693 -773100673792/9823275 32768",
        "X": "4096/11 2796544/3465 1898576466338593/20118067200 -3514845731/45056",
        "combined": "-3/44 -44003/147840 -60383042548259/125567395430400 -562055715/5905580032"},
    6: {"A": "87740416/1365 474004908032/1576575 134941783984192/260134875 131072",
        "X": "-5660672/1365 -17135724544/1576575 155102694070001861/1549836288000 -2377966040221/25559040",
        "combined": "691/2912 30301891/26906880 430960425447689651/198625916564275200 4322182941539/13400297963520"},
}


if __name__ == "__main__":
    import sys
    for degree in map(int, sys.argv[1:] or [2,3]):
        for key, row in calculate(degree).items():
            text = " ".join(map(str,row))
            print(degree, key, text, flush=True)
            if degree in BLIND and text != BLIND[degree][key]:
                raise ArithmeticError("changed bare prediction")
