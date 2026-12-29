import Canon.ComponentMatch

/-! Strict decoders of network-v1 and components-v1. No action table,
group order, multiplicity, sign or equality of representatives is trusted. -/
namespace Canon.Component
open Tokens

private def indices (n : Nat) := readMany (natural "index") n

private def bit : Parser Bool := do
  match (← nextToken "sign").toString with
  | "+" => return false
  | "-" => return true
  | _ => throw "invalid sign"

private def kind : Parser Kind := do
  expect "kind"
  let n ← natural "arity"
  let e ← match (← nextToken "exchange").toString with
    | "distinct" => pure none
    | "+" => pure (some false)
    | "-" => pure (some true)
    | _ => throw "invalid exchange rule"
  let count ← natural "slot generator count"
  let slots ← indices n
  let moves ← readMany (do
    let neg ← bit
    return Move.mk (← indices n) neg) count
  return ⟨e,slots,moves⟩

private def readMarks (name : String) (n : Nat) : Parser (List (Nat × Nat)) := do
  expect name
  let xs ← readMany (do return (← natural "position", ← natural "mark")) (← natural "mark count")
  unless xs.all (fun (i,m) => decide (i < n ∧ 0 < m ∧ m < 2^64)) &&
      (xs.zip xs.tail).all (fun (x,y) => decide (x.1 < y.1)) do throw "invalid marks"
  return xs

private def scatter (n : Nat) (xs : List (Nat × Nat)) : Array Nat :=
  xs.foldl (fun a (i,m) => a.setIfInBounds i m) (Array.replicate n 0)

def parseNetwork (text : String) : Except String Network := parseAll (do
  expect "network-v1"
  let nk ← natural "kind count"
  let nf ← natural "factor count"
  let legs ← natural "leg count"
  let free ← match (← nextToken "boundary").toString with
    | "free" => pure true
    | "pinned" => pure false
    | _ => throw "invalid boundary"
  expect "types"
  let dual ← indices (← natural "type count")
  let ks ← readMany kind nk
  let d : Context := ⟨dual.toArray,ks.toArray,free⟩
  expect "factors"
  let factors ← indices nf
  let n := d.width factors
  let fs ← readMarks "marks" nf
  let es ← readMarks "ends" n
  expect "word"
  let w ← indices n
  let x : Network := ⟨d,factors.toArray,scatter nf fs,scatter n es,legs,w.toArray⟩
  unless x.valid do throw "invalid types, factors or wiring"
  return x) text

private def readMove (d : Context) : Parser (Local d) := do
  expect "move"
  let i ← natural "kind id"
  if h : i < d.kinds.size then
    let path ← indices (← natural "slot program length")
    match e : (d.kind i).eval path with
    | none => throw "slot program index out of bounds"
    | some g =>
      if v : g.valid (d.kind i).slots then return ⟨i,g,h,eval_derives e,v⟩
      else throw "bad slot program"
  else throw "unknown slot kind"

private def readClass (d : Context) : Parser (Class d) := do
  expect "class"
  let nf ← natural "class size"
  let kinds ← indices nf
  let frames ← indices nf
  let n := d.width kinds
  let w ← indices n
  let ends ← match ← natural "end flag" with
    | 0 => pure []
    | 1 =>
      if n == 0 then throw "extraneous mark flag"
      indices n
    | _ => throw "invalid end flag"
  let c : Form := ⟨kinds,frames,w,ends⟩
  if valid : c.valid d then
    if (c.frame true).entries d > 2^26 then throw "class too large for dense replay"
    let full ← Checked.parse (c.action d false)
    if hp : (d.free && c.isOpen) = true then
      let kernel ← Checked.parse (c.action d (d.free && c.isOpen))
      if h : full.bare = kernel.bare then return ⟨c,valid,full,kernel,h⟩
      else throw "inconsistent bare sign"
    else
      have nop := Bool.eq_false_iff.mpr hp
      let kernel : Checked (c.action d (d.free && c.isOpen)) := nop.symm ▸ full
      have h : full.bare = kernel.bare := by
        dsimp [kernel]
        generalize (d.free && c.isOpen) = b at *
        cases nop
        rfl
      return ⟨c,valid,full,kernel,h⟩
  else throw "invalid or disconnected class"

private def placement (x : Network) (moves : Array (Local x.ctx)) : Parser (Placement x) := do
  let o ← natural "factor"
  let some g := moves[← natural "slot move"]? | throw "unknown slot move"
  if e : x.kinds[o]? = some g.kind then return ⟨o,g,e⟩
  else throw "slot move at wrong factor"

private def member {x : Network} (l : Layout x) (cs : Array (Class x.ctx))
    (moves : Array (Local x.ctx)) : Parser (Member l cs) := do
  expect "component"
  let i ← natural "class id"
  match h : cs[i]? with
  | none => throw "unknown class"
  | some c =>
    let rows ← readMany (placement x moves) c.form.kinds.length
    if a : compatible c.form rows then
      let qs := ports l rows
      if b : wires x c.form qs then
        if e : marks x c.form qs then
          if o : ownership l c.form rows then return ⟨i,c,h,rows,a,o,b,e⟩
          else throw "port owner mismatch"
        else throw "end marks disagree"
      else throw "component incidence disagrees"
    else throw "inconsistent frames"

structure Evidence (x : Network) where
  classes : Array (Class x.ctx)
  members : List (Member x.layout classes)

def parseEvidence (x : Network) (text : String) : Except String (Evidence x) := parseAll (do
  expect "components-v1"
  let nt ← natural "slot table count"
  let nc ← natural "class count"
  let n ← natural "component count"
  let table ← readMany (readMove x.ctx) nt
  let cs := (← readMany (readClass x.ctx) nc).toArray
  let ms ← readMany (member x.layout cs table.toArray) n
  return ⟨cs,ms⟩) text

end Canon.Component
