import Canon.Covariant.Queries

/-! Marked-source input for nondual contractions with full commutators. -/
namespace Canon.Covariant
open Tokens

private def word (marked : Bool) : Parser Word := do
  let k ← natural "factor count"
  unless 1 ≤ k ∧ k ≤ 8 do throw "expected one to eight curvature factors"
  let w ← readMany (do
    let n ← natural "number of slots"
    unless 4 ≤ n ∧ n ≤ 32 do throw "invalid factor length"
    readMany (natural "index name") n) k
  let xs := w.flatten
  unless xs.length ≤ 32 do throw "more than 32 slots"
  for i in xs do
    unless i < 16 do throw "dummy name out of range"
    unless (marked && i ≥ 14) || xs.count i == 2 do throw "unpaired index"
  if marked then
    unless xs.count 14 == 5 && xs.count 15 == 5 do throw "expected two sets of five marks"
  return w

private def marked (i : Nat) (m : Mark) : Parser Source := do
  let w ← word false
  let some t := w[i]? | throw "factor outside word"
  return .marked m t (w.eraseIdx i)

private def source (stage : Nat) : Parser Source := do
  match stage with
  | 0 =>
    expect "cyclic"
    marked (← natural "factor") .cyclic
  | 1 =>
    expect "bianchi"
    let i ← natural "factor"
    let b ← natural "pair"
    unless b < 2 do throw "invalid pair"
    marked i (.bianchi (b == 1))
  | 2 =>
    expect "commute"
    let i ← natural "factor"
    marked i (.commute (← natural "position"))
  | _ =>
    expect "dimension"
    expect "4"
    return .four (← word true)

def parse (text : String) : Except String Problem :=
  parseAll (do
    expect "covariant-v1"
    let n ← natural "column count"
    let k ← natural "stage count"
    unless k = 3 ∨ k = 4 do throw "expected three or four stages"
    let columns ← readMany (expect "column" *> word false) n
    let stages ← (List.range k).mapM fun i => do
      expect "stage"
      let len ← natural "row count"
      readMany (source i) len
    return ⟨columns, stages⟩) text

end Canon.Covariant
