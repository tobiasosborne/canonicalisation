import Canon.TensorSemantics

/-!
# A compressed permutation of symmetric dummy pairs

Swapping *entries* of a substitution table precomposes with one actual
written move. This lets replay validate a table once without expanding a
quadratic sequence of whole-product renamings.
-/

namespace Canon.Sparse
open Tensor

abbrev Pair := Nat × Bool

def ends (p : Pair) : List Nat :=
  if p.2 then [2*p.1+1, 2*p.1] else [2*p.1, 2*p.1+1]

def table (ps : List Pair) := ps.flatMap ends

def lookup (xs : List Nat) (i : Nat) := xs[i]?.getD i

def substitute (f : Nat → Nat) (xs : List Factor) :=
  xs.map fun x => Factor.mk x.kind (x.labels.map f)

def rename (ps : List Pair) (xs : List Factor) :=
  let a := (table ps).toArray
  substitute (fun i => a[i]?.getD i) xs

def Plain (d : Context) (m : Nat) : Prop :=
  d.names = [] ∧ d.pairs = List.replicate m (0, some false)

private def Legal (d : Context) (ps : List Pair) : Prop :=
  ∀ xs, Written d xs (substitute (lookup (table ps)) xs) false

variable {d : Context} {m : Nat} {ps qs : List Pair}

private theorem length_table (ps : List Pair) : (table ps).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have two : (ends p).length = 2 := by simp [ends]; split <;> rfl
    change (ends p ++ table ps).length = _
    rw [List.length_append, two, ih, List.length_cons]
    omega

private theorem exchange_lookup (pre a b post : List Nat) (eq : a.length = b.length) :
    lookup (pre ++ (b ++ (a ++ post))) =
    lookup (pre ++ (a ++ (b ++ post))) ∘ Rule.swapBlocks pre.length a.length := by
  funext i
  simp only [Function.comp_apply, lookup, Rule.swapBlocks]
  split
  · rename_i h
    rw [List.getElem?_append_left h, List.getElem?_append_left h]
  split
  · have l : i - pre.length < b.length := by omega
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left l,
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        show i+a.length-pre.length-a.length = i-pre.length by omega,
        List.getElem?_append_left l, List.getElem?_eq_getElem l]
    rfl
  split
  · have l : i-pre.length-b.length < a.length := by omega
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_left l, List.getElem?_append_right (by omega),
        show i-a.length-pre.length = i-pre.length-b.length by omega,
        List.getElem?_append_left l, List.getElem?_eq_getElem l]
    rfl
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), eq]

private theorem precompose {r : Rule} (step : Dummy d r) (pos : r.negative = false)
    (h : Legal d ps) (eq : lookup (table qs) = lookup (table ps) ∘ r.target) :
    Legal d qs := by
  intro xs
  have move := (Written.names xs step).trans (h _)
  rw [pos, Bool.false_xor] at move
  rw [eq]
  simpa only [substitute, List.map_map, Function.comp_def, Factor.rename] using move

theorem identity_table (n : Nat) :
    table ((List.range n).map fun i => (i,false)) = List.range (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [table] at *
    rw [List.range_succ, List.map_append, List.flatMap_append, ih,
        Nat.mul_succ, List.range_succ (n := 2*n+1), List.range_succ (n := 2*n), List.append_assoc]
    rfl

private theorem base (d : Context) (m : Nat) :
    Legal d ((List.range m).map fun i => (i,false)) := by
  intro xs
  have eq : lookup (List.range (2*m)) = id := by
    funext i
    by_cases h : i < 2*m
    · simp [lookup, List.getElem?_eq_getElem (by simpa using h : i < (List.range (2*m)).length)]
    · simp [lookup, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h :
        (List.range (2*m)).length ≤ i)]
  rw [identity_table,eq]
  have e : substitute id xs = xs := by simp [substitute]
  rw [e]
  exact .sort (.refl _)

private theorem legal_swap (plain : Plain d m) (pre post : List Pair) (x y : Pair)
    (size : pre.length + 2 + post.length = m)
    (h : Legal d (pre ++ x::y::post)) : Legal d (pre ++ y::x::post) := by
  let pair : Nat × Option Bool := (0, some false)
  have step := Dummy.swap (d := d) (List.replicate pre.length pair)
    (List.replicate post.length pair) 0 (some false) (some false) (by
      rw [plain.2, ← size, ← List.replicate_append_replicate, ← List.replicate_append_replicate, List.append_assoc]
      rfl)
  apply precompose step rfl h
  have len (p : Pair) : (ends p).length = 2 := by simp [ends]; split <;> rfl
  have e := exchange_lookup (table pre) (ends x) (ends y) (table post) (by rw [len,len])
  rw [length_table, len] at e
  simpa only [table,List.flatMap_append,List.flatMap_cons, Rule.target, plain.1,
    List.length_nil, List.length_replicate, Nat.zero_add] using! e

private theorem legal_perm (plain : Plain d m) (h : ps.Perm qs)
    (pre : List Pair) (size : pre.length + ps.length = m)
    (ok : Legal d (pre ++ ps)) : Legal d (pre ++ qs) := by
  induction h generalizing pre with
  | nil => exact ok
  | cons x _ ih =>
    simpa using ih (pre ++ [x]) (by simp at size ⊢; omega) (by simpa using ok)
  | swap x y rest =>
    exact legal_swap plain pre rest _ _ (by simp at size; omega) ok
  | trans p _ left right =>
    exact right pre (by rw [← p.length_eq]; exact size) (left pre size ok)

private theorem legal_flip (plain : Plain d m) (pre post : List Pair) (x : Nat)
    (size : pre.length + 1 + post.length = m)
    (h : Legal d (pre ++ (x,false)::post)) : Legal d (pre ++ (x,true)::post) := by
  let pair : Nat × Option Bool := (0, some false)
  have step := Dummy.flip (d := d) (List.replicate pre.length pair)
    (List.replicate post.length pair) 0 false (by
      rw [plain.2, ← size, ← List.replicate_append_replicate, ← List.replicate_append_replicate, List.append_assoc]
      rfl)
  apply precompose step rfl h
  have e := exchange_lookup (table pre) [2*x] [2*x+1] (table post) rfl
  rw [length_table] at e
  simpa only [table, List.flatMap_append, List.flatMap_cons, Rule.target, plain.1,
    List.length_nil, List.length_replicate, Nat.zero_add,ends,List.cons_append,
    List.nil_append, List.length_cons, Bool.false_eq_true, ite_false, ite_true] using! e

private theorem flips (plain : Plain d m) (pre ps : List Pair)
    (size : pre.length + ps.length = m)
    (ok : Legal d (pre ++ ps.map fun p => (p.1,false))) : Legal d (pre ++ ps) := by
  induction ps generalizing pre with
  | nil => exact ok
  | cons p ps ih =>
    have next : Legal d (pre ++ p :: (ps.map fun q => (q.1,false))) := by
      obtain ⟨x, b⟩ := p
      cases b
      · exact ok
      · exact legal_flip plain _ _ _ (by simp at size ⊢; omega) ok
    simpa using ih (pre ++ [p]) (by simp at size ⊢; omega) (by simpa using next)

/-- The only condition on the substitution table is a permutation of the
pair numbers. The orientation bit at every entry is free. -/
theorem rename_written (plain : Plain d m) (perm : (ps.map Prod.fst).Perm (List.range m))
    (xs : List Factor) : Written d xs (rename ps xs) false := by
  have size : ps.length = m := by simpa using perm.length_eq
  have p := perm.symm.map (fun i => (i,false))
  have ok := legal_perm plain p [] (by simp) (base d m)
  have h := flips plain [] ps (by simp [size]) (by simpa [Function.comp_def] using ok)
  simpa [rename] using! h xs

end Canon.Sparse
