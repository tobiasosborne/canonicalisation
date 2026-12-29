import Canon.SparseCoverage.Exact
import Canon.Tokens

/-!
# Graph and coverage syntax

Read input and proof separately. A DIMACS header must match the length
of the physically supplied image before allocating any vertex arrays.
The parser and I/O are outside the typed soundness theorem.
-/

namespace Canon.Sparse.Coverage
open Tokens

private def readStepRecord : Parser Step := do
  match (← nextToken "branch action").toString with
  | "visit" => return ⟨← natural "vertex", none⟩
  | "copy" => return ⟨← natural "vertex", some (← natural "source", ← natural "generator")⟩
  | _ => throw "expected visit or copy"

private def readBlock : Parser Block := do
  match (← nextToken "proof node").toString with
  | "cut" => return .cut
  | "leaf" => return .leaf
  | "split" => return .split (← readMany readStepRecord (← natural "cell size"))
  | _ => throw "expected cut, leaf or split"

def parse (text : String) : Except String Certificate :=
  parseAll (do
    expect "sparse-cover-v1"
    expect "order"
    let order ← natural "group order"
    expect "image"
    let n ← natural "number of vertices"
    let image ← readMany (natural "image vertex") n
    expect "colours"
    let colours ← readMany (natural "colour") n
    let rows ← readMany (do
      expect "row"
      readMany (natural "neighbour") (← natural "degree")) n
    expect "trace"
    let trace ← readMany (natural "changed vertices") (← natural "trace length")
    expect "generators"
    let gens ← readMany (do
      expect "gen"
      return (← readMany (natural "vertex") n).toArray) (← natural "generator count")
    expect "nodes"
    let proof ← readMany readBlock (← natural "proof size")
    return ⟨image.toArray, ⟨colours.toArray, rows.toArray⟩, trace, gens, order, proof⟩) text

def decimal (token : String) : Except String Nat := do
  if !token.isEmpty && token.all Char.isDigit then
    if let some v := token.toNat? then return v
  throw "expected ASCII decimal digits"

private def vertex (n : Nat) (token : String) : Except String Nat := do
  let i ← decimal token
  if i == 0 || i > n then throw "DIMACS vertex out of range"
  return i - 1

/-- DIMACS input uses one-based vertices and zero for omitted colours. -/
def parseGraph (text : String) (expected : Nat) : Except String Graph := do
  let mut header := false
  let mut count := 0
  let mut colours := #[]
  let mut rows : Array (List Nat) := #[]
  let mut assigned : Std.HashSet Nat := ∅
  let mut edges : Std.HashSet (Nat × Nat) := ∅
  for line in text.split '\n' do
    let fields := ((line.split protocolSpace).filter fun t => !t.isEmpty).toList.map (·.toString)
    match fields with
    | [] | "c" :: _ => continue
    | ["p", "edge", a, b] =>
      if header then throw "repeated DIMACS header"
      if (← decimal a) != expected then throw "graph and image sizes differ"
      count ← decimal b
      header := true
      colours := Array.replicate expected 0
      rows := Array.replicate expected []
    | ["n", v, c] =>
      unless header do throw "missing DIMACS header"
      let i ← vertex expected v
      if assigned.contains i then throw "repeated colour record"
      assigned := assigned.insert i
      colours := colours.setIfInBounds i (← decimal c)
    | ["e", u, v] =>
      unless header do throw "missing DIMACS header"
      let i ← vertex expected u
      let j ← vertex expected v
      if i == j then throw "loop"
      let e := (min i j, max i j)
      if edges.contains e then throw "repeated edge"
      edges := edges.insert e
      rows := rows.modify i (j :: ·)
      rows := rows.modify j (i :: ·)
    | _ => throw "malformed DIMACS record"
  unless header do throw "missing DIMACS header"
  if edges.size != count then throw "edge count mismatch"
  return ⟨colours, rows.map fun row => row.mergeSort⟩

end Canon.Sparse.Coverage
