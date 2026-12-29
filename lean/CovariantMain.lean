import Canon.Covariant.Protocol

open Canon.Covariant Canon.Linear

private def usage := "usage: canon-invar-check SOURCES EQUATIONS PROOF"

def main (args : List String) : IO UInt32 := do
  try
    let [sources, equations, proof] := args | throw (IO.userError usage)
    let p ← IO.ofExcept (parse (← IO.FS.readFile sources))
    let some x := reconstruct p | throw (IO.userError "cannot reconstruct marked identities")
    let supplied ← IO.ofExcept (parseSystem (← IO.FS.readFile equations))
    unless x.columns = supplied.columns && x.stages == supplied.stages do
      throw (IO.userError "equations differ from reconstructed rows")
    let cert ← IO.ofExcept (parseProof x (← IO.FS.readFile proof))
    let some ts := check x cert | throw (IO.userError "invalid quotient certificate")
    IO.println s!"verified {x.columns} columns {(x.stages.map List.length).sum} rows"
    for t in ts do
      IO.println s!"rank {t.size} dimension {x.columns - t.size}"
      let pivots := t.keys.mergeSort (· ≤ ·)
      IO.println (String.intercalate " " ("pivots" :: pivots.map toString))
    return 0
  catch error =>
    IO.eprintln s!"canon-invar-check: {error}"
    return 1
