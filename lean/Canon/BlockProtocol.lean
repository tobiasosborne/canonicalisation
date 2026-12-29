import Canon.Blocks
import Canon.Tokens

/-! Reader for the slot, row and copies fragment of blocks-v1. -/

namespace Canon.Blocks
open Tokens

structure Problem where
  shape : Shape
  word : Word
  n : Nat
  m : Nat

private def parseShape : Nat → Parser Shape
  | 0 => throw "block nesting exceeds 256 levels"
  | fuel+1 => do
    match (← nextToken "block shape").toString with
    | "slot" => return .slot
    | "row" =>
      let children ← readMany (parseShape fuel) (← natural "row length")
      return children.foldr Shape.row .empty
    | "copies" =>
      let sign ← match (← nextToken "exchange sign").toString with
        | "+" => pure false
        | "-" => pure true
        | _ => throw "expected '+' or '-' for exchange sign"
      let count ← natural "copy count"
      return .copies sign count (← parseShape fuel)
    | "cell" => throw "cell lies outside the proved slot, row and copies fragment"
    | _ => throw "expected slot, row or copies"

def parse (text : String) : Except String Problem := parseAll (do
  expect "blocks-v1"
  let n ← natural "word length"
  let m ← natural "alphabet size"
  let shape ← parseShape 256
  let word ← readMany (natural "input label") n
  return { shape, word, n, m }) text

def run (p : Problem) : Option (Answer Word) :=
  if validInput p.n p.m p.word [] then check p.shape p.word else none

theorem run_exact {p : Problem} {a : Answer Word} (ok : run p = some a) :
    ValidWord p.n p.m p.word ∧ p.shape.valid = true ∧ p.n = p.shape.width ∧
    Exact (family p.shape p.word) a ∧ a.total = p.shape.order := by
  unfold run at ok
  split at ok
  · rename_i h
    have valid := (validInput_iff.mp h).1
    obtain ⟨shape, width, exact, total⟩ := blocks_exact ok
    exact ⟨valid, shape, valid.1.symm.trans width, exact, total⟩
  · contradiction

end Canon.Blocks
