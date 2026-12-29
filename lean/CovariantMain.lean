import Canon.Covariant.Protocol

open Canon.Covariant Canon.Linear

private def usage := "usage: canon-invar-check SOURCES EQUATIONS PROOF [SAMPLES] | project SOURCES QUERIES | reduce SOURCES EQUATIONS PROOF QUERIES | check-answer SOURCES EQUATIONS QUERIES ANSWERS"

private def problem (sources : String) : IO Problem := do
  IO.ofExcept (parse (← IO.FS.readFile sources))

private def equations (p : Problem) (path : String) : IO System := do
  let some x := reconstruct p | throw (IO.userError "cannot reconstruct marked identities")
  let supplied ← IO.ofExcept (parseSystem (← IO.FS.readFile path))
  unless x.columns = supplied.columns && x.stages == supplied.stages do
    throw (IO.userError "equations differ from reconstructed rows")
  return x

private def verify (x : System) (proof : String) : IO (List Table) := do
  let cert ← IO.ofExcept (parseProof x (← IO.FS.readFile proof))
  let some ts := check x cert | throw (IO.userError "invalid quotient certificate")
  return ts

private def queries (p : Problem) (path : String) : IO (List Row) := do
  let qs ← IO.ofExcept (parseQueries (← IO.FS.readFile path))
  let some rs := projectMany p qs | throw (IO.userError "cannot transport queries to columns")
  return rs

private def vectors (p : Problem) (rs : List Row) : IO Unit := do
  IO.println s!"linear-vectors-v1 {p.columns.length} {rs.length}"
  for r in rs do IO.println (vectorText r)

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["project", sources, path] =>
      let p ← problem sources
      vectors p (← queries p path)
    | ["reduce", sources, rows, proof, path] =>
      let p ← problem sources
      let ts ← verify (← equations p rows) proof
      let some t := ts.getLast? | throw (IO.userError "missing final table")
      vectors p ((← queries p path).map fun r => normal t (collect r))
    | ["check-answer", sources, rows, path, answers] =>
      let p ← problem sources
      let x ← equations p rows
      let rs ← queries p path
      let as ← IO.ofExcept (parseAnswers x (← IO.FS.readFile answers))
      unless Answer.batch x.stages.flatten rs as do throw (IO.userError "invalid query witness")
      let e := as.countP fun a => match a with
        | .equal _ => true
        | .different _ => false
      IO.println s!"verified {e} equal {as.length - e} different"
    | sources :: rows :: proof :: tail =>
      let x ← equations (← problem sources) rows
      let ts ← verify x proof
      let sampleReport ← match tail with
        | [] => pure none
        | [path] => do
          let some t := ts.getLast? | throw (IO.userError "missing final table")
          let ids := free x.columns t
          let (m,vs) ← IO.ofExcept (parseSamples ids (← IO.FS.readFile path))
          unless Samples.test m ids.length vs do throw (IO.userError "sample rank check failed")
          pure (some s!"sample rank {ids.length} modulus {m}")
        | _ => throw (IO.userError usage)
      IO.println s!"verified {x.columns} columns {(x.stages.map List.length).sum} rows"
      for t in ts do
        IO.println s!"rank {t.size} dimension {x.columns - t.size}"
        let pivots := t.keys.mergeSort (· ≤ ·)
        IO.println (String.intercalate " " ("pivots" :: pivots.map toString))
      if let some report := sampleReport then IO.println report
    | _ => throw (IO.userError usage)
    return 0
  catch error =>
    IO.eprintln s!"canon-invar-check: {error}"
    return 1
