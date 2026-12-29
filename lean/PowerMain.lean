import Canon.CosetProtocol
import Canon.Power
import Canon.Protocol

open Canon

private def signText : Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

private def orderText (f : Power.Formula) : String :=
  s!"{f.base}^{f.copies} * {f.copies}!"

def main (args : List String) : IO UInt32 := do
  try
    let [input, proof, count, exchange] := args
      | throw (IO.userError "usage: canon-power-check <base.action> <base.coset> <copies> <+|->")
    let some n := if count.toSlice.all Char.isDigit then count.toNat? else none
      | throw (IO.userError "expected copies as ASCII decimal digits")
    let e ← match exchange with
      | "+" => pure false
      | "-" => pure true
      | _ => throw (IO.userError "expected '+' or '-' for exchange sign")
    let p ← IO.ofExcept (parseProblem (← IO.FS.readFile input))
    let q ← IO.ofExcept (parseCoset p.n p.m (← IO.FS.readFile proof))
    let some (s,size,fix) := Power.check p q n e
      | throw (IO.userError "invalid base certificate")
    IO.println (s!"verified {signText s} {n} copies of {q.claim.image.val} " ++
      s!"(group {orderText size}, stabiliser {orderText fix})")
    return 0
  catch error =>
    IO.eprintln s!"canon-power-check: {error}"
    return 1
