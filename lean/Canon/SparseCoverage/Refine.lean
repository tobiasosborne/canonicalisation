import Canon.SparseCoverage.Numbering

/-!
# Equivariance of executable refinement

Use the old name, degree and sorted multiset of neighbour names. Rank
identical signatures together. Each round records how many vertices
changed names. This is only an ordering invariant, never a test for
isomorphism. Both the cap and the stopping test are equivariant.
-/

namespace Canon.Sparse.Coverage
open Count

structure Colours where
  names : Gen
  trace : Word

def Colours.Match (g : Graph) (p : Nat → Nat) (a b : Colours) :=
  a.trace = b.trace ∧ ∀ i, i < g.n → act a.names i = act b.names (p i)

def signature (g : Graph) (a : Gen) (i : Nat) : Word :=
  act a i :: (g.row i).length :: ((g.row i).map (act a)).mergeSort

def ranked (g : Graph) (names : Gen) : Gen :=
  let keys := ((List.range g.n).map (signature g names)).toArray
  let ranks := indices keys.toList.mergeSort
  table g.n fun i => ranks[keys[i]?.getD []]?.getD g.n

def changes (g : Graph) (a b : Gen) : Nat :=
  (List.range g.n).countP fun v => act a v != act b v

def refine (g : Graph) : Nat → Colours → Colours
  | 0, a => a
  | fuel + 1, a =>
    let next := ranked g a.names
    let changed := changes g a.names next
    let b : Colours := ⟨next, a.trace ++ [changed]⟩
    if changed = 0 then b else refine g fuel b

def pin (g : Graph) (a : Colours) (v : Nat) : Colours :=
  ⟨table g.n (fun i => 2 * act a.names i + if i = v then 0 else 1), a.trace⟩

variable {g h : Graph} {p : Nat → Nat} {a b : Colours} {x y : Gen} {i j : Nat}

theorem ranked_at (hi : i < g.n) :
    act (ranked g x) i =
      ((List.range g.n).map (signature g x)).mergeSort.idxOf (signature g x i) := by
  have mem : signature g x i ∈ ((List.range g.n).map (signature g x)).mergeSort :=
    (List.mergeSort_perm _ _).mem_iff.mpr
    (List.mem_map_of_mem (f := signature g x) (List.mem_range.mpr hi))
  simp only [ranked, act_table hi, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  rw [indices_get mem]
  simp

private theorem sorted_words {u v : List Word} (perm : u.Perm v) :
    u.mergeSort = v.mergeSort := by
  have sorted (w : List Word) : w.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun x y : Word => decide (x ≤ y))
      (by simp; exact fun _ _ _ => List.le_trans) (by simp; exact List.le_total) w
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => List.le_antisymm)
    (sorted u) (sorted v) ((List.mergeSort_perm _ _).trans
      (perm.trans (List.mergeSort_perm _ _).symm))

theorem signature_map (cg : g.Closed) (f : Iso g h p)
    (names : ∀ i, i < g.n → act x i = act y (p i)) (hi : i < g.n) :
    signature g x i = signature h y (p i) := by
  have len : (g.row i).length = (h.row (p i)).length := by simpa using (f.rows i hi).length_eq
  simp only [signature, names i hi, len, List.cons.injEq, true_and, sorted_iff]
  apply List.Perm.trans _ ((f.rows i hi).map (act y))
  rw [List.map_map]
  exact List.Perm.of_eq (List.map_inj_left.mpr fun j hj => names _ (cg i hi j hj))

theorem ranked_map (cg : g.Closed) (f : Iso g h p)
    (names : ∀ i, i < g.n → act x i = act y (p i)) (hi : i < g.n) :
    act (ranked g x) i = act (ranked h y) (p i) := by
  have perm : ((List.range g.n).map (signature g x)).Perm
      ((List.range h.n).map (signature h y)) := by
    apply List.Perm.trans _ (f.perm.map (signature h y))
    rw [List.map_map]
    exact .of_eq (List.map_inj_left.mpr fun _ m =>
      signature_map cg f names (List.mem_range.mp m))
  rw [ranked_at hi, ranked_at (f.inside hi), sorted_words perm, signature_map cg f names hi]

theorem changes_map (cg : g.Closed) (f : Iso g h p)
    (names : ∀ i, i < g.n → act x i = act y (p i)) :
    changes g x (ranked g x) = changes h y (ranked h y) := by
  rw [changes, changes, ← f.perm.countP_eq, List.countP_map]
  apply List.countP_congr
  intro i hi
  simp only [Function.comp_apply, names _ (List.mem_range.mp hi),
    ranked_map cg f names (List.mem_range.mp hi)]

theorem refine_map (cg : g.Closed) (f : Iso g h p) (e : Colours.Match g p a b) (fuel : Nat) :
    Colours.Match g p (refine g fuel a) (refine h fuel b) := by
  induction fuel generalizing a b with
  | zero => exact e
  | succ fuel ih =>
    simp only [refine, changes_map cg f e.2]
    split
    · exact ⟨congrArg (· ++ _) e.1, fun _ hi => ranked_map cg f e.2 hi⟩
    · exact ih ⟨congrArg (· ++ _) e.1, fun _ hi => ranked_map cg f e.2 hi⟩

theorem pin_map (f : Iso g h p) (e : Colours.Match g p a b) (hi : i < g.n) :
    Colours.Match g p (pin g a i) (pin h b (p i)) := by
  refine ⟨e.1, fun j hj => ?_⟩
  have iff : p j = p i ↔ j = i := ⟨f.inj hj hi, congrArg p⟩
  simp only [pin, act_table hj, act_table (f.inside hj), e.2 j hj, iff]

end Canon.Sparse.Coverage
