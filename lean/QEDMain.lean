import Canon.QEDReplay

open Canon.QEDGraph Canon.QEDBatch Canon.QEDReplay

private def usage := "usage: canon-qed-check PAIRS PHOTONS LOOPS connected|proper all|even|none|one|one-even EXPECTED < records"

private def arguments (args : List String) : Option (Request × Nat) := do
  let [f, p, l, kind, filter, count] := args | none
  let proper ← match kind with
    | "proper" => some true
    | "connected" => some false
    | _ => none
  let rule ← match filter with
    | "all" => some Rule.all
    | "even" => some Rule.even
    | "none" => some Rule.none
    | "one" => some (Rule.one false)
    | "one-even" => some (Rule.one true)
    | _ => none
  return (⟨← f.toNat?, ← p.toNat?, ← l.toNat?, proper, rule⟩, ← count.toNat?)

private def field (s : String) : Option (List Nat) :=
  if s.isEmpty then some [] else (s.splitOn " ").mapM String.toNat?

private def parse (line : String) : Option Row := do
  let incoming :: next :: photon :: fields ← (line.splitOn "|").mapM field | none
  return ⟨⟨incoming, next, photon⟩, fields⟩

def main (args : List String) : IO UInt32 := do
  try
    let some (p, expected) := arguments args | throw (IO.userError usage)
    let stream ← IO.getStdin
    let mut seen : Seen := ∅
    let mut line := 0
    repeat
      let record ← stream.getLine
      if record.isEmpty then break
      line := line + 1
      let some row := parse record.trimAsciiEnd.toString
        | throw (IO.userError s!"malformed record {line}")
      let some next := step (test p) seen row
        | throw (IO.userError s!"invalid or repeated class at record {line}")
      seen := next
    unless seen.size = expected do
      throw (IO.userError s!"expected {expected} classes, got {seen.size}")
    IO.println s!"verified {seen.size} distinct QED classes"
    return 0
  catch error =>
    IO.eprintln s!"canon-qed-check: {error}"
    return 1
