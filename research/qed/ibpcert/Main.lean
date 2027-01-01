import Replay
import Lean.Data.Json

/-! Untrusted discovery and file I/O. Only Cert.replay decides acceptance. -/
set_option autoImplicit false
open Cert
open Lean (Json toJson fromJson?)

namespace Runner

def fields (x : Json) (keys : List String) : Except String Unit := do
  let obj ← x.getObj?
  unless obj.size == keys.length && keys.all obj.contains do
    throw s!"expected keys {keys}"

def fraction (x : Json) : Except String Fraction := do
  let p ← x.getObjValAs? P "num"
  let q ← x.getObjValAs? P "den"
  return ⟨p,q⟩

def term (x : Json) : Except String Term := do
  fields x ["num","den","powers"]
  let [a,b,c,h,u,v] ← x.getObjValAs? (List Int) "powers"
    | throw "expected six signed powers"
  return (← fraction x, ⟨0,a,b,c,h,u,v⟩)

def inputs (x : Json) (key : String) : Except String (List Term) := do
  fields x ["AABB","ABAB"]
  let terms ← (← x.getObjVal? key).getArr?
  return (← terms.mapM term).toList

def claim (x : Json) (key : String) : Except String Claim := do
  fields x ["AABB","ABAB"]
  let c ← x.getObjVal? key
  fields c ["terms","masters","through","overGammaCubed"]
  let y ← c.getObjVal? "masters"
  fields y ["T","M","N"]
  let entry := fun k => do
    let j ← y.getObjVal? k
    fields j ["num","den"]
    fraction j
  return ⟨← c.getObjValAs? Nat "terms", ← entry "T", ← entry "M", ← entry "N"⟩

structure Plan where
  seen : Std.HashSet Node := ∅
  steps : List Node := []
  edges : Nat := 0

def children (r : Eqn) : List Node :=
  r.rhs.filterMap fun (p,j) => if (P.trim p).isEmpty then none else some (orient j)

/-- Reverse postorder. The bound is on recursion depth, not the number
of rows. The verifier independently checks the returned schedule. -/
def visit : Nat → Node → Plan → Except String Plan
  | 0, _, _ => .error "depth limit exhausted"
  | fuel+1, i, plan => do
    if master i || plan.seen.contains i then return plan
    let some r := rule i | throw s!"no rule for {repr i}"
    let cs := children r
    let here := { plan with seen := plan.seen.insert i, edges := plan.edges + cs.length }
    let next ← cs.foldlM (fun out j => visit fuel j out) here
    return { next with steps := i :: next.steps }

def schedule (xs : List Term) : Except String Plan :=
  xs.foldlM (fun plan x => visit 256 (orient x.2) plan) {}

/-- Emit the DAG in *forward* order for the optional scale producer.
Index 0 stands for a master, which consumes no further pivot. -/
def graph (plan : Plan) (xs : List Term) (c : Claim) : IO Unit := do
  let mut idx : Std.HashMap Node Nat := ∅
  for i in plan.steps.reverse do
    let some r := rule i | throw (IO.userError "missing row")
    let cs := (children r).map fun j => idx.getD j 0
    IO.println (toJson (r.pivot, cs)).compress
    idx := idx.insert i (idx.size + 1)
  IO.println "inputs"
  for (x,i) in c.terms ++ xs do
    IO.println (toJson (x.den, idx.getD (orient i) 0)).compress

def jsonFile (path : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile path))

def check (path : String) (key : String) (plan : Plan) (xs : List Term) (c : Claim) : IO Unit := do
  let scale ← IO.ofExcept (fromJson? (α := P) (← jsonFile path))
  unless replay scale plan.steps xs c do
    throw (IO.userError s!"{key} replay rejected")
  IO.println s!"{key} accepted {xs.length} terms, {plan.steps.length} rows, {plan.edges} edges, scale degree {scale.length-1}"

end Runner

def main (args : List String) : IO Unit := do
  let [inputPath, claimPath, key, mode] := args
    | throw (IO.userError "expected input.json claim.json skeleton scale.json|--graph")
  let xs ← IO.ofExcept (Runner.inputs (← Runner.jsonFile inputPath) key)
  let c ← IO.ofExcept (Runner.claim (← Runner.jsonFile claimPath) key)
  let plan ← IO.ofExcept (Runner.schedule xs)
  if mode == "--graph" then Runner.graph plan xs c
  else Runner.check mode key plan xs c
