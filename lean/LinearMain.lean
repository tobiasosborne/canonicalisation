import Canon.Linear.Protocol

open Canon.Linear

private def usage := "usage: canon-linear-check SYSTEM PROOF | reduce SYSTEM PROOF VECTORS | basis SYSTEM PROOF | check-answer SYSTEM VECTORS ANSWERS"

private def system (path : String) : IO System := do
  IO.ofExcept (parseSystem (← IO.FS.readFile path))

private def verify (path cert : String) : IO (System × List Table) := do
  let x ← system path
  let p ← IO.ofExcept (parseProof x (← IO.FS.readFile cert))
  let some ts := check x p | throw (IO.userError "invalid quotient certificate")
  return (x,ts)

private def last (ts : List Table) : IO Table := do
  let some t := ts.getLast? | throw (IO.userError "no final table")
  return t

private def report (path cert : String) : IO Unit := do
  let (x,ts) ← verify path cert
  let ranks := ts.tail.map (·.size)
  let values := fun xs : List Nat => String.intercalate " " (xs.map toString)
  IO.println s!"verified rank {values ranks} dimension {values (ranks.map (x.columns - ·))}"

private def vectorText (r : Row) : String :=
  String.intercalate " " ("vector" :: toString r.length :: r.flatMap fun t =>
    [toString t.1, toString t.2])

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [path, cert] | ["check", path, cert] => report path cert
    | ["reduce", path, cert, vectors] =>
      let (x,ts) ← verify path cert
      let t ← last ts
      let qs ← IO.ofExcept (parseVectors x.columns (← IO.FS.readFile vectors))
      IO.println s!"linear-vectors-v1 {x.columns} {qs.length}"
      for q in qs do IO.println (vectorText (normal t q))
    | ["basis", path, cert] =>
      let (x,ts) ← verify path cert
      let t ← last ts
      for i in [:x.columns] do
        if t[i]?.isNone then IO.println i
    | ["check-answer", path, vectors, answers] =>
      let x ← system path
      let qs ← IO.ofExcept (parseVectors x.columns (← IO.FS.readFile vectors))
      let as ← IO.ofExcept (parseAnswers x (← IO.FS.readFile answers))
      unless Answer.batch x.stages.flatten qs as do throw (IO.userError "invalid query witness")
      let e := as.countP fun a => match a with
        | .equal _ => true
        | .different _ => false
      IO.println s!"verified {e} equal {as.length - e} different"
    | _ => throw (IO.userError usage)
    return 0
  catch error =>
    IO.eprintln s!"canon-linear-check: {error}"
    return 1
