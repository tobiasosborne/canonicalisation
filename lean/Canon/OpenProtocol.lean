import Canon.OpenReplay
import Canon.CosetProtocol

/-!
The file parser is outside the replay theorem. No generators, dimensions,
types or expected counts are taken from the proposed class list.
-/

namespace Canon.Open.Replay

open Embedding Tokens

structure Header where
  l : Nat
  r : Nat
  h : Nat
  d : Nat
  interface : Interface l r h d

private def vector (n : Nat) (field : String) : Parser (Fin n → Nat) := do
  let values ← readMany (natural field) n
  if len : values.length = n then
    return fun i => values[i.val]'(Nat.lt_of_lt_of_eq i.isLt len.symm)
  else throw s!"wrong number of {field} entries"

def parseInterface (text : String) : Except String Header := parseAll (do
  expect "gluing-v1"
  let l ← natural "left legs"
  let r ← natural "right legs"
  let h ← natural "left hidden points"
  let d ← natural "right hidden points"
  let k ← natural "pairs"
  expect "colours"
  let a ← vector l "left colour"
  let b ← vector r "right colour"
  expect "numbering"
  let xs ← readMany (natural "position in mate word") (l+r)
  if ok : checkPerm (l+r) xs then
    let numbering := Perm.ofTable (checkPerm_iff.mp ok)
    expect "first"
    let s ← readMany (cosetElement l h) (← natural "first generator count")
    expect "second"
    let t ← readMany (cosetElement r d) (← natural "second generator count")
    return ⟨l,r,h,d,⟨a,b,k,numbering,s,t⟩⟩
  else throw "invalid numbering") text

private def partners (n m : Nat) : Parser (Fin n → Option (Fin m)) := do
  let table ← vector n "partner"
  if ∀ i, table i ≤ m then
    return fun i => if ok : table i < m then some ⟨_, ok⟩ else none
  else throw "partner out of range"

private def proposal (l r h d : Nat) : Parser (Proposal l r h d) := do
  expect "matching"
  let toRight ← partners l r
  let toLeft ← partners r l
  if ok : ∀ i j, toRight i = some j ↔ toLeft j = some i then
    return (⟨toRight, toLeft, ok⟩, ← cosetTokens (l+r) (l+r+1+h+d))
  else throw "the two partner tables disagree"

def parseClasses (p : Header) (text : String) :
    Except String (List (Proposal p.l p.r p.h p.d)) := parseAll (do
  expect "classes-v1"
  readMany (proposal p.l p.r p.h p.d) (← natural "number of classes")) text

end Canon.Open.Replay
