import Canon.SparseNames

/-!
# Replay of local slot paths and factor permutations

Each row is checked against the actual signed pulls in the declaration.
Heuristics which propose a path or a substitution table are outside the
soundness argument.
-/

namespace Canon.Sparse
open Tensor

def commuting (d : Context) : Bool :=
  d.kinds.all (fun k => !k.ordered && !k.odd)

variable {d : Context} {xs ys : List Factor} {b : Bool}

private theorem even (h : commuting d) (i : Nat) :
    (d.kind i).ordered = false ∧ (d.kind i).odd = false := by
  by_cases lt : i < d.kinds.length
  · have k := List.all_eq_true.mp h _ (List.getElem_mem lt)
    simpa [Context.kind, List.getElem?_eq_getElem lt] using k
  · simp only [Context.kind,List.getElem?_eq_none (Nat.le_of_not_gt lt),Option.getD_none]
    exact ⟨rfl,rfl⟩

/-- All permutations of a commuting even list, including repeated rows. -/
theorem reorder (h : commuting d) (p : xs.Perm ys) (pre : List Factor) :
    Written d (pre ++ xs) (pre ++ ys) false := by
  induction p generalizing pre with
  | nil => exact .sort (.refl _)
  | cons x _ ih => simpa using ih (pre ++ [x])
  | swap x y rest =>
    have step := Written.interchange (d := d) pre y x rest (.inl (even h _).1)
    simpa [crossing, (even h _).2] using step
  | trans _ _ left right => exact (left pre).trans (right pre)

private theorem localAt {x : Factor} {g : SlotMove}
    (mem : g ∈ (d.kind x.kind).moves) (pre post : List Factor) :
    LocalMove d (pre ++ x::post) (pre ++ x.pull g::post) g.negative := by
  induction pre with
  | nil => exact .slot _ _ _ mem
  | cons f _ ih => exact .head f ih

/-- Replay one row using the indicated generator indices. -/
def runRow (d : Context) (y : Factor) : List Nat → Factor → Option Bool
  | [], x => if x = y then some false else none
  | i::steps, x =>
    match (d.kind x.kind).moves[i]? with
    | none => none
    | some g => (runRow d y steps (x.pull g)).map (fun c => g.negative ^^ c)

theorem row_written {x y : Factor} {steps : List Nat}
    (ok : runRow d y steps x = some b) (pre post : List Factor) :
    Written d (pre ++ x::post) (pre ++ y::post) b := by
  induction steps generalizing x b with
  | nil =>
    simp [runRow] at ok
    rw [ok.1, ok.2]
    exact .sort (.refl _)
  | cons i steps ih =>
    rw [runRow] at ok
    split at ok
    · contradiction
    · rename_i g hit
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .trans (.localMove (localAt (List.mem_of_getElem? hit) pre post)) (ih hc)

/-- The proposal assumes the common adjacent-transposition presentation.
A different generating set can make it fail safely. -/
private def proposal (x y : Factor) : List Nat := Id.run do
  let mut row := x.labels.toArray
  let mut path := #[]
  for label in y.labels, i in [0:y.labels.length] do
    let mut j := i
    for k in [i:row.size] do
      if row[k]? == some label then break
      j := j+1
    if j >= row.size then return []
    for k in [0:j-i] do
      let pos := j-k-1
      row := row.swapIfInBounds pos (pos+1)
      path := path.push pos
  return path.toList

def rows (d : Context) : List Factor → List Factor → Option Bool
  | [], [] => some false
  | x::as, y::bs =>
    match runRow d y (proposal x y) x with
    | none => none
    | some s => (rows d as bs).map (fun t => s ^^ t)
  | _, _ => none

theorem rows_written (ok : rows d xs ys = some b) (pre : List Factor) :
    Written d (pre ++ xs) (pre ++ ys) b := by
  induction xs generalizing ys b pre with
  | nil =>
    cases ys with
    | nil =>
      simp [rows] at ok
      rw [ok]
      exact .sort (.refl _)
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [rows] at ok
      split at ok
      · contradiction
      · rename_i s hit
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ok
        exact (row_written hit pre xs).trans (by simpa using ih ht (pre ++ [y]))

def permutes (p : List Nat) (n : Nat) := decide (p.mergeSort = List.range n)

theorem permutes_sound {p : List Nat} {n : Nat} (h : permutes p n) :
    p.Perm (List.range n) := by
  have eq : p.mergeSort = List.range n := of_decide_eq_true h
  rw [← eq]
  exact (List.mergeSort_perm _ _).symm

def shuffle (ys : List Factor) (p : List Nat) : List Factor :=
  let a := ys.toArray
  p.map fun i => a[i]?.getD ⟨0,[]⟩

private theorem shuffle_perm {p : List Nat} (h : permutes p ys.length) :
    (shuffle ys p).Perm ys := by
  let pick := fun i : Nat => ys.toArray[i]?.getD (⟨0,[]⟩ : Factor)
  have read : (List.range ys.length).map pick = ys := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [pick,List.getElem?_eq_getElem hi]
  exact (permutes_sound h).map pick |>.trans (.of_eq read)

/-- Perform a whole-table dummy substitution, then local paths and one
factor permutation. No dense action or generator trace across rows. -/
def accepts (d : Context) (m : Nat) (xs ys : List Factor) (p : List Nat)
    (ps : List Pair) (s : Bool) : Bool :=
  permutes (ps.map Prod.fst) m && permutes p ys.length &&
    decide (rows d (rename ps xs) (shuffle ys p) = some s)

theorem accepts_written {m : Nat} {p : List Nat} {ps : List Pair}
    (plain : Plain d m) (comm : commuting d)
    (ok : accepts d m xs ys p ps b) : Written d xs ys b := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
  have first := rename_written plain (permutes_sound ok.1.1) xs
  have middle := rows_written ok.2 []
  have last := reorder comm (shuffle_perm ok.1.2) []
  simpa using (first.trans middle).trans last

end Canon.Sparse
