import Canon.SparseCoverage.Protocol

open Canon.Sparse.Coverage

def main (args : List String) : IO UInt32 := do
  try
    let (graph, proof, limit) ← match args with
      | [a, b] => pure (a, b, none)
      | [a, b, n] => pure (a, b, some (← IO.ofExcept (decimal n)))
      | _ => throw (IO.userError
          "usage: canon-sparse-cover-check input.dimacs proof.cover [max-proof-nodes]")
    let c ← IO.ofExcept (parse (← IO.FS.readFile proof))
    let g ← IO.ofExcept (parseGraph (← IO.FS.readFile graph) c.image.size)
    match bounded g c (limit.getD c.proof.length) with
    | none => throw (IO.userError "inconclusive, proof exceeds node limit")
    | some false => throw (IO.userError "invalid sparse coverage proof")
    | some true =>
      IO.println s!"verified canonical sparse graph, {g.n} vertices, {c.generators.length} generators, order {c.order}, {c.proof.length} proof nodes"
      return 0
  catch error =>
    IO.eprintln s!"canon-sparse-cover-check: {error}"
    return 1
