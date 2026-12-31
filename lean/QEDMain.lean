import Canon.QEDChords.Coverage
import Canon.Tokens

open Canon.Tokens (canonicalNat?)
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
  return (⟨← canonicalNat? f, ← canonicalNat? p, ← canonicalNat? l, proper, rule⟩, ← canonicalNat? count)

private def field (s : String) : Option (List Nat) :=
  if s.isEmpty then some [] else (s.splitOn " ").mapM canonicalNat?

private def parse (line : String) : Option Row := do
  let incoming :: next :: photon :: fields ← (line.splitOn "|").mapM field | none
  return ⟨⟨incoming, next, photon⟩, fields⟩

private def marked (input : String) : IO UInt32 := do
  let some ⟨g, [edges]⟩ := parse input | throw (IO.userError "expected incoming|next|photon|edges")
  let some m := parseEdges edges | throw (IO.userError "malformed edge triples")
  let stream ← IO.getStdin
  let line ← stream.getLine
  let some fields := (line.trimAsciiEnd.toString.splitOn "|").mapM field
    | throw (IO.userError "malformed marked claim")
  unless (← stream.getLine).isEmpty do
    throw (IO.userError "expected one marked claim")
  if let some reason := markError g m fields then throw (IO.userError reason)
  IO.println "verified marked QED class"
  return 0

def main (args : List String) : IO UInt32 := do
  try
    if let ["--mark", input] := args then return ← marked input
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
    if let ⟨0, photons+1, chords+1, _, .one even⟩ := p then
      let total := oneCount photons chords even
      unless seen.size = total do
        throw (IO.userError s!"incomplete one-cycle replay: expected {total} classes, got {seen.size}")
    unless seen.size = expected do
      throw (IO.userError s!"expected {expected} classes, got {seen.size}")
    IO.println s!"verified {seen.size} distinct QED classes"
    return 0
  catch error =>
    IO.eprintln s!"canon-qed-check: {error}"
    return 1
