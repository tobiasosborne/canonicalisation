import Canon.QEDChords
import Canon.Tokens

open Canon.Tokens (canonicalNat?)
open Canon.QEDBatch Canon.QEDChords.Replay

private def usage := "usage: canon-qed-chords-check OTHER_VERTICES OTHER_PHOTONS < records"

private def field (s : String) : Option (List Nat) :=
  if s.isEmpty then some [] else (s.splitOn " ").mapM canonicalNat?

private def parse (line : String) : Option Row := do
  let [incoming, next, photon, bit] ← (line.splitOn "|").mapM field | none
  return ⟨⟨incoming, next, photon⟩, [bit]⟩

def main (args : List String) : IO UInt32 := do
  try
    let some [n, p] := args.mapM canonicalNat? | throw (IO.userError usage)
    let stream ← IO.getStdin
    let mut seen : Seen := ∅
    -- Keep error reporting independent of the set consumed by step.
    let mut line := 0
    repeat
      let record ← stream.getLine
      if record.isEmpty then break
      line := line + 1
      let some row := parse record.trimAsciiEnd.toString
        | throw (IO.userError s!"malformed record {line}")
      let some next := step (test n p) seen row
        | throw (IO.userError s!"invalid or repeated circle at record {line}")
      seen := next
    let expected := (Canon.QEDCounts.photons n p).toNat
    unless seen.size = expected do
      throw (IO.userError s!"expected {expected} circles, got {seen.size}")
    if expected == 0 then
      IO.println "no rooted circles: dimensions admit no diagram"
    else
      IO.println s!"verified all {expected} rooted circles"
    return 0
  catch error =>
    IO.eprintln s!"canon-qed-chords-check: {error}"
    return 1
