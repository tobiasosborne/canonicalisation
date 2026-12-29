import Canon.CosetProtocol
import Canon.Power
import Canon.SharedSign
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
    let shared := args.head? == some "--shared"
    let [input, proof, count, exchange] := if shared then args.drop 1 else args
      | throw (IO.userError "usage: canon-power-check [--shared] <base.action> <base.coset> <copies> <+|->")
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
    let (a,b) ← if shared then do
      let some u := SignedImage.shared q
        | throw (IO.userError "invalid stabiliser chain")
      let display := fun f : Power.Formula =>
        let localOrder := f.base / SignedImage.factor u
        let factor := SignedImage.factor (decide (0 < n) && u)
        s!"{localOrder}^{n} * {n}! * {factor}"
      pure (display size, display fix)
    else pure (orderText size, orderText fix)
    IO.println (s!"verified {signText s} {n} copies of {q.claim.image.val} " ++
      s!"(group {a}, stabiliser {b})")
    return 0
  catch error =>
    IO.eprintln s!"canon-power-check: {error}"
    return 1
