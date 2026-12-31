import Canon.Glued.Protocol

open Canon.Glued.Protocol

private def sign : Canon.Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

def main (args : List String) : IO UInt32 := do
  try
    let [path, cert] := args
      | throw (IO.userError "usage: canon-glued-check INPUT CLAIM")
    let checked ← IO.ofExcept (replay (← IO.FS.readFile path) (← IO.FS.readFile cert))
    let r := checked.answer
    let s := r.signs
    IO.println s!"verified {checked.supplied.degree} vertices"
    IO.println s!"orders {r.full.order} {r.orbit} {r.cut.order} {r.placements} {r.matchings}"
    IO.println s!"left {r.left.order} {r.left.image} {r.left.kernelOrder}"
    IO.println s!"right {r.right.order} {r.right.image} {r.right.kernelOrder}"
    IO.println ("signs " ++ String.intercalate " " ([s.alternating, s.exchange,
      s.markedAlternating, s.markedExchange, s.mixed].map sign))
    IO.println s!"basis {r.basis.length}"
    for (m, q) in r.basis do IO.println s!"{m} {q.num} {q.den}"
    return 0
  catch error =>
    IO.eprintln s!"canon-glued-check: {error}"
    return 1
