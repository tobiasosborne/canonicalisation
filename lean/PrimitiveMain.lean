import Canon.PrimitiveProducts
import Canon.PrimitiveTwist

open Canon.Primitive

private def pairs (xs : List Nat) : Option Edges := do
  let mut out := #[]
  let mut rest := xs
  for _ in [:xs.length / 2] do
    let a :: b :: tail := rest | none
    out := out.push (a,b)
    rest := tail
  guard rest.isEmpty
  return out.toList

private def routes (n : Nat) (xs : List Nat) : Option (Forest × List Nat) := do
  guard (n ≤ xs.length / 3)
  let mut out : Forest := #[]
  let mut rest := xs
  for _ in [:n] do
    let r :: d :: p :: tail := rest | none
    out := out.push ⟨r,d,p⟩
    rest := tail
  return (out, rest)

private def quotient (n : Nat) (xs : List Nat) : Option Bool := do
  let (rs, rest) ← routes n xs
  return forestOK rs (← pairs rest).toArray

private def presentation (n : Nat) (xs : List Nat) : Option Bool := do
  let m :: k :: tail := xs | none
  let (rs, payload) ← routes n tail
  guard (2*m + 3*k ≤ payload.length)
  let links ← pairs (payload.take (2*m))
  let mut rest := payload.drop (2*m)
  let mut rules := #[]
  for _ in [:k] do
    let a :: b :: c :: more := rest | none
    rules := rules.push (a,b,c)
    rest := more
  let mut terms : Products.Terms := #[]
  for _ in [:n] do
    let rank :: p :: size :: more := rest | none
    let word := more.take size
    guard (word.length == size)
    terms := terms.push ⟨rank,p,word⟩
    rest := more.drop size
  guard rest.isEmpty
  return Products.verify rs links.toArray rules terms

private def replay (line : String) : Bool := Id.run do
  let kind :: tail := line.trimAsciiEnd.toString.splitOn " " | return false
  let some (n :: xs) := tail.mapM String.toNat? | return false
  if kind == "R" then return (presentation n xs).getD false
  if kind == "Q" then return (quotient n xs).getD false
  if n > 24 then return false
  if kind == "T" then
    let a :: b :: c :: d :: m :: rest := xs | return false
    if rest.length != 9 * n then return false
    let some es := pairs ((rest.drop n).take (4*n)) | return false
    let some fs := pairs (rest.drop (5*n)) | return false
    return Twist.verify n es fs ⟨a,b,c,d⟩ m (rest.take n)
  if xs.length > 4 * n + 2 then return false
  match kind, xs with
  | "P", _ =>
    let some es := pairs xs | return false
    return check n es
  | "C", m :: w :: rest =>
    let some es := pairs rest | return false
    return reject n es m w
  | _, _ => return false

def main (args : List String) : IO UInt32 := do
  let [] := args | IO.eprintln "usage: canon-primitive-check < claims"; return 1
  let input ← IO.getStdin
  let mut count := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    count := count + 1
    unless replay line do
      IO.eprintln s!"invalid primitive claim on line {count}"
      return 1
  if count == 0 then IO.eprintln "no claims"; return 1
  IO.println s!"verified {count} claims"
  return 0
