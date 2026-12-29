import Canon.SparseOrder

open Canon

def main (args : List String) : IO UInt32 := do
  try
    let [file, proof] := args
      | throw (IO.userError "usage: canon-sparse-check input.tensor proof.witness")
    let x ← IO.ofExcept (Tensor.parseSyntax (← IO.FS.readFile file))
    let q ← IO.ofExcept (Sparse.parse (← IO.FS.readFile proof))
    unless Sparse.check x q do
      throw (IO.userError "signed sparse transport verification failed")
    let result := match q.sign with
      | .zero => "zero"
      | .negative => "transport -"
      | .positive => "transport +"
    let lower := Sparse.Count.bound q
    let noun := if lower = 1 then "map" else "maps"
    IO.println s!"verified {result}, {q.generators.length} signed loops, at least {lower} vertex {noun}"
    return 0
  catch error =>
    IO.eprintln s!"canon-sparse-check: {error}"
    return 1
