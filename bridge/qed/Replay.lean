import Signed

/-!
Read one or more cases and report a verdict for each. A case is a text file
of lines `row <library record>`, `word <letters>`, `move <bit> <names>` and
`class <weight> <fixers> <letters>`. A case is accepted only by
`Bridge.accept`, whose meaning is `Bridge.accepted`.

A signed case has lines `turn <odd> <bit> <names>` in place of `move`, and
`arrow <odd> <bit> <names>|<letters>|<letters>` for a word, the move applied
to it and the image. Each `signed <letters>|<plus> <minus>` is a representative
with its signed weight, left empty if there is none, and each following line
`fixer <odd> <bit> <names>` is a move that fixes it. It must also pass
`Bridge.signs`, whose meaning is `Bridge.signed_tables`.
-/

open Canon Bridge
open Canon.Tokens (canonicalNat?)

structure Case where
  rows : Array QEDBatch.Row := #[]
  words : Array Word := #[]
  moves : Array Move := #[]
  classes : Array (Class Word) := #[]
  turns : Array Turn := #[]
  arrows : Array Arrow := #[]
  signed : Array Signed := #[]

private def numbers (s : String) : Option (List Nat) :=
  if s.isEmpty then some [] else (s.splitOn " ").mapM canonicalNat?

private def turn (s : String) : Option Turn := do
  let odd :: bit :: names ← numbers s | none
  guard (odd ≤ 1 && bit ≤ 1)
  return ⟨odd == 1, bit == 1, names⟩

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
  | "turn" => return { c with turns := c.turns.push (← turn body) }
  | "arrow" =>
    let [move, word, rep] := body.splitOn "|" | none
    return { c with arrows := c.arrows.push ⟨← numbers word, ← turn move, ← numbers rep⟩ }
  | "signed" =>
    let [rep, weight] ← (body.splitOn "|").mapM numbers | none
    let weight ← match weight with
      | [] => some none
      | [p, m] => some (some (p, m))
      | _ => none
    return { c with signed := c.signed.push ⟨rep, [], weight⟩ }
  | "fixer" =>
    let t ← turn body
    let last ← c.signed.back?
    return { c with signed := c.signed.pop.push { last with fixers := last.fixers ++ [t] } }
  | _ => none

private def read (path : String) : IO (Option Case) := do
  let text ← IO.FS.readFile path
  return (text.splitOn "\n").dropLast.foldlM add {}

/-- The first failing part of `signs`, or what it accepted. -/
private def signedVerdict (P : Nat) (words : List Word) (c : Case) : String :=
  let (turns, arrows, cs) := (c.turns.toList, c.arrows.toList, c.signed.toList)
  let reps := (c.classes.map Class.rep).toList
  if signs P turns words arrows reps cs then
    let odd := arrows.countP fun a => a.turn.odd
    let none := cs.countP fun c => c.weight.isNone
    s!", {odd} odd arrows, {none} forced zeros, {(needed cs).length} values needed"
  else if !character turns then "rejected character"
  else if !framed turns then "rejected frame"
  else if !(cs.map Signed.rep = reps && lawful P turns cs) then "rejected action"
  else if !transported P turns words arrows then "rejected arrows"
  else if !stabilised P turns cs then "rejected stabiliser"
  else "rejected signed weights"

private def verdict (n p : Nat) (c : Case) : String :=
  let (rows, words, classes) := (c.rows.toList, c.words.toList, c.classes.toList)
  let moves := if c.turns.isEmpty then c.moves.toList else c.turns.toList.map Turn.move
  if accept n p rows words moves classes then
    let found := s!"accepted {words.length} diagrams, {moves.length} moves, {classes.length} classes"
    if c.turns.isEmpty then found else
      let more := signedVerdict (p+1) words c
      if more.startsWith "rejected" then more else found ++ more
  -- Only name the reason here. The decision is `accept` and `signs` alone.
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
