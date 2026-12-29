import Canon.OrbitColors
import Canon.CosetCheck

/-!
# Compact coset-v1 certificate elaboration and acceptance

Preorder controls only elaboration. The trusted mathematical conclusion is
about the original action and submitted claim, for any resulting row list.
-/

namespace Canon.CompactCoset

open Embedding CosetCheck
open CosetBound (Words)

variable {n m : Nat}

-- Keep the array outside the returned closure. Eta-expanding a function
-- that internally calls ofFn would rebuild the table on *every* lookup.
private def table {d : Nat} (a : Array (Fin d)) (h : a.size = d) (i : Fin d) : Fin d :=
  a[i.val]'(by rw [h]; exact i.isLt)

private def densePerm (p : Perm n) : Perm n :=
  let push := Array.ofFn p.push
  let pull := Array.ofFn p.pull
  let f := table push Array.size_ofFn
  let g := table pull Array.size_ofFn
  have hf : f = p.push := funext fun _ => Array.getElem_ofFn _
  have hg : g = p.pull := funext fun _ => Array.getElem_ofFn _
  ⟨f, g, by rw [hf, hg]; exact p.pull_push, by rw [hf, hg]; exact p.push_pull⟩

def materialize (g : SignedPerm n m) : SignedPerm n m :=
  ⟨densePerm g.position, densePerm g.label, g.negative⟩

theorem materialize_eq (g : SignedPerm n m) : materialize g = g :=
  SignedPerm.ext (fun _ => Array.getElem_ofFn _) (fun _ => Array.getElem_ofFn _) rfl

inductive Node where
  | leaf
  | prune
  | reuse (index : Nat)
  | split (children : List Nat) (edges : List (Nat × Nat))
  deriving Repr

structure Proof (n m : Nat) where
  groupChain : ChainProof.Proof (Point n m)
  fixerChain : ChainProof.Proof (Point n m)
  claim : CosetCheck.Claim n m
  search : List Node

private abbrev Row (n m : Nat) := Coset.Row (SignedPerm n m) (Words n m)

private structure Cursor (n m : Nat) where
  nodes : List Node
  keys : Array (Nat × SignedPerm n m) := #[]
  rows : Array (Row n m) := #[]

private def child (t r : SignedPerm n m) : SignedPerm n m :=
  materialize ((group n m).mul t ((group n m).inv r))

private def prune (cache : OrbitColors.Cache n m) (x : Words n m) (ds : Levels n m) (i : Nat) (t : SignedPerm n m) :
    Row n m :=
  let y := (validWordAction n m).act x t
  let bound := OrbitColors.minimum cache (Coset.reps ds) y
  ⟨i, t, .prune bound⟩

/-- An orbit edge with fixer k suggests the sibling q reached from p by
t⁻¹ k t. The row verifier checks s⁻¹ k u in the residual group with
s = t rₚ⁻¹ and u = t r_q⁻¹, including every earlier base point. -/
private def siblings (cache : OrbitColors.Cache n m) (x : Words n m) (fixers : List (SignedPerm n m))
    (L : Chain.Level (SignedPerm n m) (Point n m)) (ds : Levels n m)
    (i : Nat) (t : SignedPerm n m) (starts : List Nat) (edges : List (Nat × Nat))
    (rows : Array (Row n m)) : Option (Array (Row n m)) := do
  let B := pointAction n m
  let K := group n m
  let images := L.reps.map (B.act L.base)
  let mut reached := starts.toArray
  let mut out := rows
  for (a, f) in edges do
    let j ← reached[a]?
    let r ← L.reps[j]?
    let k ← fixers[f]?
    let z := K.mul (K.mul (K.inv t) k) t
    let point := B.act (B.act L.base r) z
    let q ← images.findIdx? (fun v => decide (v = point))
    guard (!reached.contains q)
    let target ← L.reps[q]?
    out := out.push ⟨i, child t target, .transfer (child t r) k⟩
    reached := reached.push q
  for (r, j) in L.reps.zipIdx do
    if !reached.contains j then
      out := out.push (prune cache x ds i (child t r))
  return out

/-- Read one subtree, recursing only on strictly shorter chain suffixes.
A reuse index may point only to a previously encountered node at this depth.
Such a subtree is necessarily complete in preorder. -/
private def consume (cache : OrbitColors.Cache n m) (x : Words n m) (fixers : List (SignedPerm n m)) :
    Levels n m → Nat → SignedPerm n m → Cursor n m → Option (Cursor n m)
  | ds, i, t, st => do
    let node :: nodes := st.nodes | none
    let next := {st with nodes, keys := st.keys.push (i,t)}
    match node with
    | .leaf => return {next with rows := st.rows.push ⟨i, t, .collapse⟩}
    | .prune => return {next with rows := st.rows.push (prune cache x ds i t)}
    | .reuse index =>
      let (depth, s) ← st.keys[index]?
      guard (depth == i)
      return {next with rows := st.rows.push ⟨i, t, .reuse s⟩}
    | .split starts edges =>
      let L :: rest := ds | none
      guard (decide starts.Nodup)
      let after ← starts.foldlM (fun acc j => do
        let r ← L.reps[j]?
        consume cache x fixers rest (i+1) (child t r) acc) next
      let out ← siblings cache x fixers L rest (i+1) t starts edges after.rows
      return {after with rows := out.push ⟨i, t, .split⟩}

def expand (cache : OrbitColors.Cache n m) (x : Words n m) (ls : Levels n m) (q : Proof n m) : Option (Rows n m) := do
  let st ← consume cache x q.claim.fixers ls 0 (group n m).one {nodes := q.search}
  guard st.nodes.isEmpty
  return st.rows.toList

def check (p : Problem) (q : Proof p.n p.m) : Option Counts :=
  if h : validInput p.n p.m p.input p.generators then
    let hp : p.Valid := validInput_iff.mp h
    let B := pointAction p.n p.m
    (ChainProof.certify B materialize (encodeAll hp.2) q.groupChain).bind fun ls =>
    (ChainProof.certify B materialize q.claim.fixers q.fixerChain).bind fun fs =>
    let cache := OrbitColors.build ls
    (expand cache (input hp) ls q).bind fun rows =>
      finish hp (OrbitColors.verify cache) q.claim ls fs rows
  else none

/-- No hypothesis about the chain, bound, fixer list or search remains. -/
theorem check_verified {p : Problem} {q : Proof p.n p.m} {a : Counts}
    (ok : check p q = some a) : CosetCheck.Verified p q.claim a := by
  unfold check at ok
  split at ok
  · rename_i h
    obtain ⟨ls, groupOK, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨fs, stabOK, next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨rows, _, result⟩ := Option.bind_eq_some_iff.mp next
    exact finish_verified (validInput_iff.mp h)
      (ChainProof.certify_valid materialize_eq groupOK)
      (ChainProof.certify_valid materialize_eq stabOK) OrbitColors.bound_valid result
  · contradiction

end Canon.CompactCoset
