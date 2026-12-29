import Canon.CompactCoset
import Canon.Tokens

/-!
The token boundary is outside the acceptance theorem. Every mathematical
permutation and word is validated before it enters the typed certificate.
-/

namespace Canon

open Tokens Embedding CompactCoset

private def programOp : Parser ChainProof.Op := do
  let divide ← match (← nextToken "operation").toString with
    | "*" => pure false
    | "/" => pure true
    | _ => throw "expected '*' or '/' in program"
  return ⟨divide, ← natural "left operand", ← natural "right operand"⟩

private def chainLayer (n m : Nat) : Parser (ChainProof.Layer (Point n m)) := do
  let index ← natural "base point"
  if h : index < n + m + 2 then
    let base := Point.ofIndex (n := n) (m := m) ⟨index, h⟩
    let width ← natural "prefix length"
    let edges ← readMany edge (← natural "edge count")
    return ⟨base, width, edges⟩
  else throw "base point out of range"

private def chainProof (n m : Nat) : Parser (ChainProof.Proof (Point n m)) := do
  expect "program"
  let program ← readMany programOp (← natural "program length")
  let strong ← readPath "strong"
  expect "levels"
  let layers ← readMany (chainLayer n m) (← natural "level count")
  return ⟨program, strong, layers⟩

private def parseNode : Parser Node := do
  match (← nextToken "search node").toString with
  | "leaf" => return .leaf
  | "prune" => return .prune
  | "reuse" => return .reuse (← natural "earlier node")
  | "split" =>
    let children ← readMany (natural "child index") (← natural "child count")
    let edges ← readMany edge (← natural "transfer count")
    return .split children edges
  | _ => throw "unknown search node"

def cosetElement (n m : Nat) : Parser (SignedPerm n m) := do
  let g ← generator n m
  if h : checkPerm n g.positions && checkPerm m g.labels then
    let pass := Bool.and_eq_true_iff.mp h
    let valid : g.Valid n m := ⟨checkPerm_iff.mp pass.1, checkPerm_iff.mp pass.2⟩
    return materialize (encode valid)
  else throw "invalid signed permutation"

/-- A separate caller-supplied problem determines the dimensions and generators. -/
def cosetTokens (n m : Nat) : Parser (CompactCoset.Proof n m) := do
  expect "coset-v1"
  expect "group"
  let groupChain ← chainProof n m
  expect "fixers"
  let fixers ← readMany (cosetElement n m) (← natural "fixer count")
  expect "stabiliser"
  let fixerChain ← chainProof n m
  expect "result"
  let sign ← resultSign
  let image ← readMany (natural "result label") n
  if h : validInput n m image [] then
    expect "transporter"
    let transporter ← cosetElement n m
    expect "search"
    let search ← readMany parseNode (← natural "search length")
    return ⟨groupChain, fixerChain,
      ⟨⟨image, (validInput_iff.mp h).1⟩, sign, transporter, fixers⟩, search⟩
  else throw "invalid result word"

def parseCoset (n m : Nat) (text : String) : Except String (CompactCoset.Proof n m) :=
  parseAll (cosetTokens n m) text

def isCosetProof (text : String) : Bool :=
  ((text.split protocolSpace).find? fun token => !token.isEmpty) == some "coset-v1".toSlice

end Canon
