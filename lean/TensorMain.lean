import Canon.TensorProtocol

open Canon

private def symbol : Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

private def row (xs : List Nat) : String := String.intercalate " " (xs.map toString)

private def actionText (p : Problem) : IO Unit := do
  IO.println s!"action-v1 {p.n} {p.m} {p.generators.length}"
  IO.println (row p.input)
  for g in p.generators do
    let s := if g.negative then "-" else "+"
    IO.println (String.intercalate " " (s :: (g.positions ++ g.labels).map toString))

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--action",file] =>
      let x ← IO.ofExcept (Tensor.parse (← IO.FS.readFile file))
      actionText x.action
    | [file,proof] =>
      let x ← IO.ofExcept (Tensor.parse (← IO.FS.readFile file))
      let q ← IO.ofExcept (parseCoset x.action.n x.action.m (← IO.FS.readFile proof))
      let some a := Tensor.check x q | throw (IO.userError "tensor verification failed")
      let fields := [a.counts.groupOrder, a.counts.stabiliserOrder, a.kinds.length] ++
        a.kinds ++ [a.image.length] ++ a.image
      IO.println s!"verified {symbol a.sign} {row fields}"
    | _ => throw (IO.userError "usage: canon-tensor-check [--action] input.tensor [proof.coset]")
    return 0
  catch error =>
    IO.eprintln s!"canon-tensor-check: {error}"
    return 1
