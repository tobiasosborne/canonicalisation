"""Print closed statements about this package's data for the Lean kernel.

    replay.py --residues   Replay.lean applied to the three T polynomials
    replay.py --faces      Trace.lean applied to the rooted minors

The claimed residues are the stored column B_lead. The polynomials and the
minors are recomputed here, without producer code.
"""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import sys

import cartesian
import projection
import tables
import uv

HERE = Path(__file__).resolve().parent
TIMES = "abctuv"


def seed(size):
    """Integer rows for atanh(T)/T and scale*(T/atanh T)/(1-T^2)."""
    common = lcm(*range(1, 2*size, 2))
    odd = [common//(2*i+1) for i in range(size)]
    first = []
    for i in range(size):
        first.append(1-sum(Q(1, 2*(i-j)+1)*first[j] for j in range(i)))
    scale = lcm(*(x.denominator for x in first))
    return scale, common, odd, [int(x*scale) for x in first]


def ranks(rows):
    scale = lcm(*(Q(x).denominator for row in rows for x in row))
    return scale, [[int(x*scale) for x in row] for row in rows]


def structure(name, kind, values):
    return f"def {name} : {kind} := ⟨{', '.join(map(str, values))}⟩"


def residues(claim, limit=tables.LAST):
    """One kernel evaluation covers every stored order."""
    size = limit+3
    scale, rows = ranks(projection.polynomials(cartesian.modes(), limit))
    entries = [f"⟨{claim[n].numerator}, {claim[n].denominator}⟩" for n in range(2, limit+1)]
    yield (HERE/"Replay.lean").read_text()
    yield "open Independent.Replay\nset_option maxRecDepth 20000"
    yield structure("rows", "Ranks", [scale, *rows])
    yield structure("start", "Seed", seed(size))
    yield f"def claim : List Entry := [{', '.join(entries)}]"
    yield f"theorem replay : check rows start {limit} claim = true := by decide +kernel"
    yield """theorem residue (i : Nat) (e : Entry) (he : claim[i]? = some e) :
    0 < e.den ∧ e.den*numerator rows (2+i) (skip 2 (advance 1 start.first) i) =
      e.num*start.scale*rows.scale*2^(2*(2+i)-1) := (sound _ _ _ _ replay).2.2.2 e i he
#print axioms residue"""
    # The kernel must refuse wrong data. Each line alters one entry.
    k = limit//2
    yield f"""example : check rows start {limit} (claim.dropLast) = false := by decide +kernel
example : check rows start {limit} (claim.modify {k} (fun e => ⟨e.num+1, e.den⟩)) = false := by
  decide +kernel
example : check {{rows with rank2 := rows.rank2.modify {k} (· + 1)}} start {limit} claim = false := by
  decide +kernel
example : check rows {{start with first := start.first.modify {k} (· + 1)}} {limit} claim = false := by
  decide +kernel"""


def monomial(mask, power, terminals=0):
    """A surviving time is a deleted conductance, so print the complement."""
    factors = [TIMES[i] for i in range(6) if not (mask | terminals) >> i & 1]
    return "*".join(factors+["q"]*power) or "1"


def faces(data):
    yield (HERE/"Trace.lean").read_text()
    yield "open Independent.Trace"
    names = {(): "U", (0, 1): "A", (1, 2): "B", (2, 3): "C", (0, 3): "D",
             (0, 2): "X", (1, 3): "Y"}
    for mark, name in names.items():
        poly = sorted(data[mark].items())
        total = " + ".join(f"({c})*{monomial(m, q, sum(1 << i for i in mark))}" for (m, q), c in poly)
        matrix = "(form a b c t u v q)"
        value = f"marked {matrix} (edge {mark[0]}) (edge {mark[1]})" if mark else f"det {matrix}"
        used = "form, marked, edge, dot, cross" if mark else "form, det, dot, cross"
        yield f"""theorem minor{name} (a b c t u v q : Rat) : {value} = {total} := by
  simp only [{used}]
  grind"""
        yield f"def {name} : Support := [{', '.join(f'({m}, {q})' for (m, q), _ in poly)}]"
    yield """/-- No subset of short times has a negative margin. Eight are marginal. -/
theorem margins_hold : ∀ f ∈ List.range 64, f ≠ 0 → census U A B C D X Y f = true := by
  decide +kernel
/-- Losing the determinant terms without a photon time changes the census. -/
example : (List.range 64).all (fun f => f == 0 ||
    census (U.filter (fun t => t.1 &&& 48 != 0)) A B C D X Y f) = false := by
  decide +kernel
#print axioms margins_hold"""


def main():
    if sys.argv[1:] == ["--residues"]:
        raw = tables.load()[0]
        print(*residues({n: row["B_lead"] for n, row in raw.items()}), sep="\n")
    elif sys.argv[1:] == ["--faces"]:
        print(*faces(uv.all_masks()), sep="\n")
    else:
        sys.exit("usage: replay.py --residues|--faces")


if __name__ == "__main__":
    main()
