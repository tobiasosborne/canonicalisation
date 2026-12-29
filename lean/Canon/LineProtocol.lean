import Canon.LineCheck
import Canon.Tokens

/-!
# Scalar coefficient replay protocol

The equations come from the caller. The depth, potential and choice of
edges are untrusted. Parsing uses exact rationals with the producer's
unsigned 64-bit bound on reduced fractions.
-/

namespace Canon.LineCheck
open Tokens
open Torus (Turn)

private def vertex (n : Nat) : Parser (Fin n) := do
  let i ← natural "vertex"
  if h : i < n then return ⟨i,h⟩
  throw "vertex outside the system"

private def turn : Parser Turn := do
  let p ← natural "phase numerator"
  let q ← natural "phase denominator"
  unless p < q && q < 2^64 && Nat.gcd p q == 1 do
    throw "expected a reduced phase between zero inclusive and one exclusive"
  return Turn.ofRat (mkRat p q)

def parseSystem (text : String) : Except String ((n : Nat) × Array (Edge n Turn)) :=
  parseAll (do
    expect "lines-v1"
    let n ← natural "variable count"
    let m ← natural "equation count"
    let es ← readMany (do
      let i ← vertex n
      let j ← vertex n
      return Edge.mk i j (← turn)) m
    return ⟨n,es.toArray⟩) text

private def witness : Parser (Option Nat) := do
  let token ← nextToken "witness"
  if token == "-".toSlice then return none
  if token.all Char.isDigit then
    if let some k := token.toNat? then return some k
  throw "expected an edge number or a dash"

def parseForest (n : Nat) (text : String) : Except String (Forest n Turn) :=
  parseAll (do
    expect "line-forest-v1"
    unless (← natural "variable count") == n do throw "wrong number of variables"
    let nodes ← readMany (do
      let root ← vertex n
      let depth ← natural "depth"
      return Node.mk root depth (← turn) (← witness)) n
    let a := nodes.toArray
    if h : a.size = n then return (Vector.mk a h).get
    throw "wrong forest length") text

end Canon.LineCheck
