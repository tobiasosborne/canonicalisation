import Canon.Linear.Witness
import Canon.Tokens

/-!
# Text protocol for the independent checker

All wire formats use the common ASCII tokenizer. Counts are checked
against the actual records, including empty rows and empty stages.
The soundness results concern the typed values after decoding.
-/
namespace Canon.Linear
open Tokens

inductive Answer where
  | equal (combination : Row)
  | different (assignment : Row)

namespace Answer

def test (S : List Row) (q : Row) : Answer → Bool
  | .equal u => Linear.equal S q [] u
  | .different u => Linear.different S q [] u

def batch (S : List Row) : List Row → List Answer → Bool
  | [], [] => true
  | q :: qs, a :: as => a.test S q && batch S qs as
  | _, _ => false

def means (S : List Row) (q : Row) : Answer → Prop
  | .equal _ => Equivalent S q []
  | .different u => Models S (assignment u) ∧ ¬ Equivalent S q []

inductive Correct (S : List Row) : List Row → List Answer → Prop
  | nil : Correct S [] []
  | cons {q qs a as} : means S q a → Correct S qs as → Correct S (q :: qs) (a :: as)

theorem sound {S qs : List Row} {as : List Answer} (h : batch S qs as) :
    Correct S qs as := by
  induction qs generalizing as with
  | nil => cases as with
    | nil => exact .nil
    | cons => contradiction
  | cons q qs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      rw [batch, Bool.and_eq_true] at h
      refine .cons ?_ (ih h.2)
      cases a with
      | equal => exact equal_sound h.1
      | different => exact different_sound h.1

end Answer

private def decimal (s : String) : Option Nat := do
  guard (s.toSlice.all Char.isDigit)
  s.toNat?

def rational (s : String) : Option Rat := do
  let (num, den) ← match s.splitOn "/" with
    | [a] => some (a,1)
    | [a,b] => (decimal b).map (fun d => (a,d))
    | _ => none
  let neg := num.startsWith "-"
  let n ← decimal (if neg then (num.drop 1).toString else num)
  guard (n ≠ 0 ∧ den ≠ 0)
  return mkRat (if neg then -(n : Int) else n) den

private def row (n : Nat) : Parser Row := do
  let count ← natural "term count"
  let ts ← readMany (do
    let i ← natural "index"
    unless i < n do throw "index out of range"
    let some q := rational (← nextToken "coefficient").toString | throw "invalid nonzero rational"
    return (i,q)) count
  unless ordered ts do throw "expected increasing indices"
  return ts

private def groups : List (Option Row) → List Row → List (List Row) → Except String (List (List Row))
  | [], [], out => .ok out.reverse
  | [], _ :: _, _ => .error "missing final stage"
  | none :: xs, rs, out => groups xs [] (rs.reverse :: out)
  | some r :: xs, rs, out => groups xs (r :: rs) out

def parseSystem (text : String) : Except String System :=
  parseAll (do
    expect "linear-v1"
    let n ← natural "column count"
    unless n ≤ 4294967294 do throw "too many columns"
    let rows ← natural "row count"
    let stages ← natural "stage count"
    unless 0 < stages do throw "expected at least one stage"
    let data ← readMany (do
      match (← nextToken "row or stage").toString with
      | "row" => return some (← row n)
      | "stage" => return none
      | _ => throw "expected row or stage") (rows + stages)
    let .ok ds := groups data [] [] | throw "missing final stage"
    unless ds.length = stages do throw "incorrect stage count"
    return ⟨n,ds⟩) text

private def splitStages : List (List Rule) → List Choice → Except String (List Stage)
  | [], [] => .ok []
  | [], _ => .error "excess pivots"
  | rs :: ss, ps => do
    let (here,rest) := ps.splitAt rs.length
    unless here.length = rs.length do throw "short pivot list"
    return ⟨rs,here⟩ :: (← splitStages ss rest)

def parseProof (x : System) (text : String) : Except String Proof :=
  parseAll (do
    expect "linear-proof-v1"
    let count ← natural "stage count"
    unless count = x.stages.length do throw "incorrect stage count"
    let stages ← readMany (do
      expect "stage"
      let len ← natural "rule count"
      readMany (do
        expect "rule"
        let i ← natural "pivot"
        return (i, ← row i)) len) count
    expect "modulus"
    let m ← natural "modulus"
    expect "pivots"
    let k ← natural "pivot count"
    let ps ← readMany (do
      let i ← natural "row"
      let j ← natural "column"
      unless j < x.columns do throw "pivot column out of range"
      return (i,j)) k
    match splitStages stages ps with
    | .error msg => throw msg
    | .ok ss => return ⟨m,ss⟩) text

def parseVectors (n : Nat) (text : String) : Except String (List Row) :=
  parseAll (do
    expect "linear-vectors-v1"
    let columns ← natural "column count"
    unless n = columns do throw "incorrect column count"
    let count ← natural "vector count"
    readMany (expect "vector" *> row n) count) text

def parseAnswers (x : System) (text : String) : Except String (List Answer) :=
  parseAll (do
    expect "linear-answer-v1"
    let count ← natural "answer count"
    let m := (x.stages.map List.length).sum
    readMany (do
      match (← nextToken "answer").toString with
      | "equal" => return Answer.equal (← row m)
      | "different" => return Answer.different (← row x.columns)
      | _ => throw "expected equal or different") count) text

def vectorText (r : Row) : String :=
  String.intercalate " " ("vector" :: toString r.length :: r.flatMap fun t =>
    [toString t.1, toString t.2])

end Canon.Linear
