import Canon.SparseCoverage.Protocol
import Canon.SparseTensorCover.Protocol

open Canon.Sparse.Coverage

-- Diagnostic only, after failed replay. A shorter but syntactically valid
-- stream may still owe a block for the root or for a visit.
private def unfinished (proof : Tape) : Bool :=
  let visits := proof.foldl (fun n b => match b with
    | .split steps => n + steps.countP (fun s => s.copy.isNone)
    | _ => n) 1
  proof.length < visits

def main (args : List String) : IO UInt32 := do
  try
    let tensor := args.head? == some "--tensor"
    let (graph, proof, limit) ← match (if tensor then args.drop 1 else args) with
      | [a, b] => pure (a, b, none)
      | [a, b, n] => pure (a, b, some (← IO.ofExcept (decimal n)))
      | _ => throw (IO.userError
          "usage: canon-sparse-cover-check [--tensor] input proof.cover [max-proof-nodes]")
    if tensor then
      let x ← IO.ofExcept (Canon.Tensor.parse (← IO.FS.readFile graph))
      let q ← IO.ofExcept ((Canon.Sparse.TensorCover.parse x (← IO.FS.readFile proof)).mapError
        fun e => s!"inconclusive, cannot parse proof ({e})")
      let count := q.cover.proof.length
      if count > limit.getD count then throw (IO.userError "inconclusive, proof exceeds node limit")
      unless Canon.Sparse.TensorCover.check x q do
        if unfinished q.cover.proof then throw (IO.userError "inconclusive, incomplete proof tree")
        throw (IO.userError "invalid signed tensor coverage proof")
      let sign := match q.sign with
        | .positive => "+"
        | .negative => "-"
        | .zero => "0"
      IO.println s!"verified canonical sparse tensor, sign {sign}, order {q.order}, {count} proof nodes"
      return 0
    let c ← IO.ofExcept ((parse (← IO.FS.readFile proof)).mapError fun e =>
      s!"inconclusive, cannot parse proof ({e})")
    let g ← IO.ofExcept (parseGraph (← IO.FS.readFile graph) c.image.size)
    match bounded g c (limit.getD c.proof.length) with
    | none => throw (IO.userError "inconclusive, proof exceeds node limit")
    | some false =>
      if unfinished c.proof then throw (IO.userError "inconclusive, incomplete proof tree")
      throw (IO.userError "invalid sparse coverage proof")
    | some true =>
      IO.println s!"verified canonical sparse graph, {g.n} vertices, {c.generators.length} generators, order {c.order}, {c.proof.length} proof nodes"
      return 0
  catch error =>
    IO.eprintln s!"canon-sparse-cover-check: {error}"
    return 1
