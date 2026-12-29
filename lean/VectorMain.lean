import Canon.VectorProtocol

open Canon.VectorContraction

private def symbol : Canon.Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

def main (args : List String) : IO UInt32 := do
  try
    let [file,proof] := args
      | throw (IO.userError "usage: canon-vector-check input.tensor proof.vector")
    let x ← IO.ofExcept (parse (← IO.FS.readFile file))
    let c ← IO.ofExcept (parseClaim (← IO.FS.readFile proof))
    let n := x.pairs
    let flips := if x.metric.isSome then s!"2^{n} * " else ""
    unless check x c do throw (IO.userError "invalid permutation or claim")
    IO.println (s!"verified {symbol c.sign} range {2*n} " ++
      s!"(group {2*n}! * {flips}{n}!, stabiliser {flips}{n}!)")
    return 0
  catch error =>
    IO.eprintln s!"canon-vector-check: {error}"
    return 1
