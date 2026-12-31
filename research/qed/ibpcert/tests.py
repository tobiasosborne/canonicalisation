"""Small independent oracle and mutations of the real four-photon data."""
from copy import deepcopy
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json


def exercise(directory, label, xs, claim, scale, *, accept=False):
    for name, value in (("input", xs), ("claim", claim), ("scale", scale)):
        (directory / name).write_text(json.dumps(value))
    proc = run(["build/replay", directory / "input", directory / "claim", "AABB",
                directory / "scale"], capture_output=True, text=True)
    if accept:
        if proc.returncode or "AABB accepted" not in proc.stdout:
            raise AssertionError((label, proc.stdout, proc.stderr))
    elif proc.returncode != 1 or "AABB replay rejected" not in proc.stderr:
        raise AssertionError((label, proc.returncode, proc.stdout, proc.stderr))
    print(label, "accepted" if accept else "rejected", flush=True)


def oracle(directory):
    # J(1,1) from Schröder and Vuorinen, hep-ph/0503209, (6.26).
    # F = (3d-10)(3d-8). Test the M multiplier separately.
    def product(*factors):
        out = [1]
        for factor in factors:
            old, out = out, [0] * (len(out)+len(factor)-1)
            for i,a in enumerate(old):
                for j,b in enumerate(factor):
                    out[i+j] += a*b
        return out

    e, t, u, v = [-4,1], [-3,1], [-7,2], [-2,1]
    f = product([-10,3], [-8,3])
    item = {"powers":[1,1,1,1,1,1], "num":[1], "den":[1]}
    weights = {
        "T": {"num":product(v,v,[-18,5]), "den":product([8],e,e,t)},
        "M": {"num":f, "den":product([4],e,u)},
        "N": {"num":f, "den":product([16],e,e)},
    }
    target = {"terms":1, "masters":weights, "through":0, "overGammaCubed":{}}
    xs, claim = {"AABB":[item],"ABAB":[]}, {"AABB":target,"ABAB":{}}
    # The unit six-line integral uses only linear pivots and the simplest
    # mixed moments. A deliberately redundant scale avoids using discovery.
    scale = product([2**40], e,e,t,t,u,[-6,2],[-7,2],[-8,2],[-14,4])
    exercise(directory, "unit six-line oracle", xs, claim, scale, accept=True)
    weights["M"] = {"num":product([4],e), "den":u}
    exercise(directory, "lost prefactor of M", xs, claim, scale)


def mutations(directory):
    xs = json.loads(Path("../background/z2.json").read_text())
    claim = json.loads(Path("../masters/z2.first.json").read_text())
    scale = json.loads(Path("hints/z2.AABB.json").read_text())
    bad = deepcopy(xs)
    bad["AABB"][0]["powers"][0] = 1
    exercise(directory, "changed signed numerator", bad, claim, scale)
    bad, fewer = deepcopy(xs), deepcopy(claim)
    del bad["AABB"][0]
    fewer["AABB"]["terms"] -= 1
    exercise(directory, "lost orbit mate with adjusted count", bad, fewer, scale)
    bad = deepcopy(claim)
    num = bad["AABB"]["masters"]["T"]["num"]
    for i in range(9):  # Add (d-4)^8, invisible to the finite-part comparison.
        num[i] += comb(8,i)*(-4)**(8-i)
    exercise(directory, "high-order T corruption", xs, bad, scale)
    bad = deepcopy(xs)
    bad["AABB"][0]["den"] = [0,0]
    exercise(directory, "zero input denominator", bad, claim, scale)
    exercise(directory, "zero scale", xs, claim, [0,0])
    exercise(directory, "insufficient scale", xs, claim, [1])


if __name__ == "__main__":
    with TemporaryDirectory(dir="build") as directory:
        oracle(Path(directory))
        mutations(Path(directory))
