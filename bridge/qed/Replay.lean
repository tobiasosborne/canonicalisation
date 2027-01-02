import Partition

/-!
Read one or more cases and report a verdict for each. A case is a text file
of lines `row <library record>`, `word <letters>`, `move <bit> <names>` and
`class <weight> <fixers> <letters>`. A case is accepted only by
`Bridge.accept`, whose meaning is `Bridge.accepted`.
-/

open Canon Bridge
open Canon.Tokens (canonicalNat?)

structure Case where
  rows : Array QEDBatch.Row := #[]
  words : Array Word := #[]
  moves : Array Move := #[]
  classes : Array (Class Word) := #[]

private def numbers (s : String) : Option (List Nat) :=
  if s.isEmpty then some [] else (s.splitOn " ").mapM canonicalNat?

private def add (c : Case) (line : String) : Option Case := do
  let kind :: rest := line.splitOn " " | none
  let body := " ".intercalate rest
  match kind with
  | "row" =>
    let [incoming, next, photon, bit] ← (body.splitOn "|").mapM numbers | none
    return { c with rows := c.rows.push ⟨⟨incoming, next, photon⟩, [bit]⟩ }
  | "word" => return { c with words := c.words.push (← numbers body) }
  | "move" =>
    let bit :: names ← numbers body | none
    guard (bit ≤ 1)
    return { c with moves := c.moves.push ⟨bit == 1, names⟩ }
  | "class" =>
    let weight :: fixers :: rep ← numbers body | none
    return { c with classes := c.classes.push ⟨rep, weight, fixers⟩ }
  | _ => none

private def read (path : String) : IO (Option Case) := do
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").dropLast.foldlM add {}

private def verdict (n p : Nat) (c : Case) : String :=
  let (rows, words, moves, classes) :=
    (c.rows.toList, c.words.toList, c.moves.toList, c.classes.toList)
  if accept n p rows words moves classes then
    s!"accepted {words.length} diagrams, {moves.length} moves, {classes.length} classes"
  -- Only name the reason here. The decision is `accept` alone.
  else if !complete n p rows then "rejected library rows"
  else if !decide ((words.map (table (p+1))).Perm (rows.map QEDBatch.Row.input)) then
    "rejected bijection"
  else if !exact (acts (p+1) moves) words classes then "rejected partition"
  else "rejected moves"

def main (args : List String) : IO UInt32 := do
  let some [n, p] := (args.take 2).mapM canonicalNat?
    | IO.eprintln "usage: Replay OTHER_VERTICES OTHER_PHOTONS CASE..."; return 2
  for path in args.drop 2 do
    match ← read path with
    | some c => IO.println (verdict n p c)
    | none => IO.println "rejected malformed case"
  return 0
