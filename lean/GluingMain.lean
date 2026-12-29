import Canon.OpenProtocol

open Canon.Open.Replay

def main (args : List String) : IO UInt32 := do
  try
    let [input, proof] := args
      | throw (IO.userError "usage: canon-gluing-check <interface.glue> <proof.classes>")
    let p ← IO.ofExcept (parseInterface (← IO.FS.readFile input))
    let xs ← IO.ofExcept (parseClasses p (← IO.FS.readFile proof))
    let some reps := check p.interface xs
      | throw (IO.userError "gluing class verification failed")
    let mass := (reps.map fun x => x.counts.orbit).sum
    IO.println s!"verified {reps.length} classes covering {mass} typed gluings"
    return 0
  catch error =>
    IO.eprintln s!"canon-gluing-check: {error}"
    return 1
