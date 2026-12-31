"""Rebuild the on-shell table and generate closed Lean checks of its entries."""
import argparse
from pathlib import Path
from match import (ROOT, COMPLETE_TO, PROJECTED_TO, batch, coefficients, read_rows)


def csv_text(rows):
    yield "n,U0,F,Xd,Xs,Xr,R0,R,Z,P,H"
    for n, row in rows.items():
        xr, rational = ("", "") if row.x_rational is None else (
            row.x_rational, row.finite()['1'])
        yield ",".join(map(str, (n, row.one, row.two, row.x_double,
                                row.x_simple, xr, row.offset, rational,
                                row.zeta, row.pi2, row.pi2_log2)))


def window(values):
    return "⟨" + ",".join(map(str, values)) + "⟩"


def lean(rows):
    a = read_rows(ROOT/"adjacent"/"bare.txt", PROJECTED_TO)
    x = read_rows(ROOT/"matching"/"streamed.csv", COMPLETE_TO, "n,Xd,Xs,Xr")
    cuts = read_rows(ROOT/"crossed"/"coefficients.csv", PROJECTED_TO,
                     "n,G_lead,B_lead,X_zeta3")
    lower = batch(PROJECTED_TO)
    yield """import Periods
open QED.Matching
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
"""
    for n, row in rows.items():
        one, two, f = lower[n]
        mixed, banana, xz = cuts[n]
        # Distinguish the pole predictions from the integral inputs at every n.
        yield f"""theorem projections_{n} :
    let u : Window Rat := {window(one)}
    let v : Window Rat := {window(two)}
    let a : Window Rat := {window(a[n][:3])}
    let g := slope {n} u
    let p : Rat := {4-4*n}
    (v.a = 3*g/4 ∧ v.b = ({f})+(p-3/2)*u.a+3*p*u.b/4) ∧
    a.a = 4^{n}*aDouble p u ∧ a.b = 4^{n}*aSimple p u ({f}) ∧
    (32*4^{n} : Rat) = ({a[n][3]}) ∧
    mixedLead {n} g = ({mixed}) ∧ xZeta {n} g ({banana}) = ({xz}) ∧
    (remaining {n} u v a 0).a = ({row.x_double}) ∧
    (remaining {n} u v a 0).b = ({row.x_simple}) ∧
    (localUV p u v).a*4^{n} = ({row.x_double}) ∧
    (localUV p u v).b*4^{n} = ({row.x_simple}) ∧
    offset {n} u v a = ({row.offset}) ∧
    periods {n} g ({banana}) 0 1 0 = ({row.zeta}) ∧
    periods {n} g ({banana}) 1 0 0 = ({row.pi2}) ∧
    periods {n} g ({banana}) 0 0 1 = ({row.pi2_log2}) := by decide +kernel"""
        if n in x:
            yield f"""theorem complete_{n} :
    let u : Window Rat := {window(one)}
    let v : Window Rat := {window(two)}
    let a : Window Rat := {window(a[n][:3])}
    let b : Window Rat := {window(x[n][:3])}
    b = remaining {n} u v a ({row.x_rational}) ∧
    xZeta {n} (slope {n} u) ({banana}) = ({xz}) ∧
    (combine {n} a b).add (counterterm {n} 0 0 0 u v) =
      ⟨0,0,{row.finite()["1"]}⟩ := by decide +kernel"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--lean", action="store_true")
    action.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rows = coefficients()
    if args.lean:
        print(*lean(rows), sep="\n")
    else:
        text = "\n".join(csv_text(rows)) + "\n"
        if args.check:
            if Path(__file__).with_name("sequence.csv").read_bytes() != text.encode("ascii"):
                raise SystemExit("stored sequence differs from the computed rows")
            print(f"Checked n=2..{PROJECTED_TO} projections, complete n=2..{COMPLETE_TO}.")
        else:
            print(text, end="")


if __name__ == "__main__":
    main()
