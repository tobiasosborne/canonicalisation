import Canon.CosetProtocol
import Canon.TensorSemantics

/-! Parser for the caller's tensor-v1 input. No frame or generators are read from a certificate. -/
namespace Canon.Tensor
open Tokens

private def flag (yes no : String) : Parser Bool := do
  let s := (← nextToken s!"'{yes}' or '{no}'").toString
  if s == yes then return true
  if s == no then return false
  throw s!"expected '{yes}' or '{no}'"

private def space : Parser Space := do
  let metric ← match (← nextToken "metric").toString with
    | "0" => pure none
    | "+" => pure (some false)
    | "-" => pure (some true)
    | _ => throw "expected a metric sign or 0"
  return ⟨metric, ← natural "dummy count"⟩

private def move (n : Nat) : Parser SlotMove := do
  return ⟨← flag "-" "+", ← readMany (natural "slot index") n⟩

private def kind : Parser Kind := do
  let ordered ← flag "ordered" "commuting"
  let odd ← flag "-" "+"
  let n ← natural "rank"
  let slots ← readMany (natural "slot type") n
  return ⟨ordered, odd, slots, ← readMany (move n) (← natural "move count")⟩

private def name : Parser Name := do
  return ⟨← flag "fixed" "free", ← natural "name type"⟩

private def factor (kinds : Array Kind) : Parser Factor := do
  let k ← natural "kind"
  let some decl := kinds[k]? | throw "undeclared kind"
  return ⟨k, ← readMany (natural "index") decl.slots.length⟩

/-- Mirror the dense producer's conservative size estimate, using arbitrary
precision and the written factors before sorting or allocating pair ends. -/
def entries (x : Term) : Nat :=
  let slots := x.labels.length
  let copies := x.factors.length
  let moves := (x.factors.map fun f => (x.ctx.kind f.kind).moves.length + 1).sum
  (slots + x.ctx.bound + copies) * (moves + 2 * x.ctx.pairCount)

/-- Syntax shared by the sparse and dense replay engines. Each caller
must check validity before use. Parsing alone imposes no action bound. -/
def parseSyntax (text : String) : Except String Term :=
  parseAll (do
    expect "tensor-v1"
    expect "types"
    let ts ← readMany space (← natural "type count")
    expect "kinds"
    let ks ← readMany kind (← natural "kind count")
    expect "names"
    let ns ← readMany name (← natural "name count")
    expect "factors"
    let fs ← readMany (factor ks.toArray) (← natural "factor count")
    return Term.mk ⟨ts,ks,ns⟩ fs) text

def parse (text : String) : Except String Term := do
  let x ← parseSyntax text
  if entries x > 2^26 then throw "tensor action too large for dense replay"
  unless validate x do throw "invalid tensor declarations, factors or index use"
  return x

end Canon.Tensor
