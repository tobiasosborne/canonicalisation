import Canon.VectorCheck

/-! A specialised reader of the rank-one fragment of tensor-v1. -/
namespace Canon.VectorContraction
open Tokens

private def requireNat (n : Nat) (field : String) : Parser Unit := do
  unless (← natural field) == n do throw s!"expected {n} for {field}"

private def bitToken : Parser Bool := do
  match (← nextToken "sign bit").toString with
  | "+" => return false
  | "-" => return true
  | _ => throw "expected a sign bit"

private def label : Parser Nat := do
  requireNat 0 "factor kind"
  natural "dummy end"

def parse (text : String) : Except String Input := parseAll (do
  expect "tensor-v1"
  expect "types"
  requireNat 1 "type count"
  let metric ← match ← resultSign with
    | .zero => pure none
    | .positive => pure (some false)
    | .negative => pure (some true)
  let pairs ← natural "dummy count"
  expect "kinds"
  requireNat 1 "kind count"
  expect "commuting"
  let odd ← bitToken
  requireNat 1 "rank"
  requireNat 0 "slot type"
  requireNat 0 "move count"
  expect "names"
  requireNat 0 "name count"
  expect "factors"
  requireNat (2*pairs) "factor count"
  let labels ← readMany label (2*pairs)
  return ⟨pairs,metric,odd,labels.toArray⟩) text

def parseClaim (text : String) : Except String Claim := parseAll (do
  expect "vector-v1"
  return ⟨← natural "pair count", ← bitToken, ← resultSign⟩) text

end Canon.VectorContraction
