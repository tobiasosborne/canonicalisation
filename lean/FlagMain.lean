import Canon.FlagIncidence.Replay
import Canon.SparseCoverage.Protocol

open Canon.FlagIncidence Canon.Sparse.Coverage

private def word (args : List String) : IO (Nat × Array Nat) := do
  let w := (← IO.ofExcept (args.mapM decimal)).toArray
  if w.size % 4 != 0 then
    throw (IO.userError "mate word length must be a multiple of four")
  return (w.size / 4, w)

private def certificate (path : String) : IO Certificate := do
  IO.ofExcept (parse (← IO.FS.readFile path))

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "closed" :: left :: proof :: mates =>
      let left ← IO.ofExcept (decimal left)
      let (n, w) ← word mates
      if left > n then throw (IO.userError "left vertex count exceeds total")
      let c ← certificate proof
      unless checkQuartic n left w c do
        throw (IO.userError "invalid closed mate word or sparse coverage proof")
      IO.println s!"verified closed quartic, {n} vertices, order {c.order}"
    | "piece" :: free :: pinned :: mates =>
      let (n, w) ← word mates
      let c ← certificate free
      let d ← certificate pinned
      unless checkPiece n w c d do
        throw (IO.userError "invalid piece mate word or sparse coverage proof")
      IO.println s!"verified quartic piece, {n} vertices, order {c.order}, kernel {d.order}, boundary {c.order / d.order}"
    | _ =>
      throw (IO.userError ("usage: canon-flag-check closed LEFT_VERTICES proof.cover MATE ...\n" ++
        "   or: canon-flag-check piece free.cover pinned.cover MATE ..."))
    return 0
  catch error =>
    IO.eprintln s!"canon-flag-check: {error}"
    return 1
