import Canon.Torus

/-!
A constructive, column-at-a-time reference producer for integer row
certificates. Pivots may have arbitrary sign and magnitude. No Smith
divisibility conditions are required for an equation over a divisible group.
-/

namespace Canon.Torus
variable {R C : Type} [DecidableEq R]

/-- Partial elimination on the active rows and remaining columns. -/
structure Trace (rs : List R) (cs : List C) (D : Matrix R C) where
  edits : List (Edit R)
  pivots : List (R × C)
  tri : Triangular cs (reduce edits D) pivots
  active : ∀ p ∈ pivots, p.1 ∈ rs
  cover : ∀ i ∈ rs, (∃ j, (i,j) ∈ pivots) ∨ ∀ j ∈ cs, reduce edits D i j = 0
  inactive : ∀ i, i ∉ rs → reduce edits D i = D i
  preserve : ∀ j, (∀ i ∈ rs, D i j = 0) → ∀ i ∈ rs, reduce edits D i j = 0

variable {rs : List R} {cs : List C} {D : Matrix R C}

omit [DecidableEq R] in
theorem Triangular.weaken {ps : List (R × C)} (h : Triangular cs D ps) (j : C) :
    Triangular (j :: cs) D ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨i,k⟩ := p
    obtain ⟨a,b,c,d⟩ := h
    exact ⟨List.mem_cons_of_mem _ a, b, c, ih d⟩

private def skip (t : Trace rs cs D) (j : C) (hz : ∀ i ∈ rs, D i j = 0) :
    Trace rs (j :: cs) D where
  edits := t.edits
  pivots := t.pivots
  tri := t.tri.weaken j
  active := t.active
  cover := by
    intro i hi
    rcases t.cover i hi with hp | h
    · exact .inl hp
    · exact .inr (List.forall_mem_cons.mpr ⟨t.preserve j hz i hi, h⟩)
  inactive := t.inactive
  preserve := t.preserve

private def pivot {i : R} (nd : rs.Nodup) (hi : i ∈ rs) (j : C) (nz : D i j ≠ 0)
    (hz : ∀ r ∈ rs.erase i, D r j = 0) (t : Trace (rs.erase i) cs D) :
    Trace rs (j :: cs) D where
  edits := t.edits
  pivots := (i,j) :: t.pivots
  tri := by
    have same := t.inactive i (by simp [nd.mem_erase_iff])
    exact ⟨by simp, by rw [same]; exact nz,
      fun p hp => t.preserve j hz _ (t.active p hp), t.tri.weaken j⟩
  active := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact hi
    · exact List.erase_subset (t.active p h)
  cover := by
    intro r hr
    by_cases h : r = i
    · subst r; exact .inl ⟨j, by simp⟩
    have h' := (List.mem_erase_of_ne h).mpr hr
    rcases t.cover r h' with ⟨k,hk⟩ | he
    · exact .inl ⟨k,List.mem_cons_of_mem _ hk⟩
    · exact .inr (List.forall_mem_cons.mpr ⟨t.preserve j hz r h', he⟩)
  inactive := fun r hr => t.inactive r fun h => hr (List.erase_subset h)
  preserve := by
    intro k h r hr
    by_cases e : r = i
    · subst r
      rw [t.inactive i (by simp [nd.mem_erase_iff]), h i hi]
    · exact t.preserve k (fun _ m => h _ (List.erase_subset m)) r
        ((List.mem_erase_of_ne e).mpr hr)

private def weight (rs : List R) (D : Matrix R C) (j : C) :=
  (rs.map fun i => (D i j).natAbs).sum

private structure Step (rs : List R) (D : Matrix R C) (j : C) where
  edit : Edit R
  shrinks : weight rs (reduce [edit] D) j < weight rs D j
  inactive : ∀ i, i ∉ rs → reduce [edit] D i = D i
  preserve : ∀ k, (∀ i ∈ rs, D i k = 0) → ∀ i ∈ rs, reduce [edit] D i k = 0

private def subtract {i k : R} {j : C} (hi : i ∈ rs) (hk : k ∈ rs) (ne : i ≠ k)
    (nz : D k j ≠ 0) (le : (D k j).natAbs ≤ (D i j).natAbs) : Step rs D j := by
  let q := D i j / D k j
  let e := Edit.sub i k ne q
  let B := reduce [e] D
  have at_i (l : C) : B i l = D i l - q * D k l := by
    simp [B, e, reduce, transform, edit]
    rfl
  have away (r : R) (h : r ≠ i) : B r = D r := by
    funext l
    simp [B, e, reduce, transform, edit, h]
  refine ⟨e, ?_, fun r h => away r (by grind), ?_⟩
  · have decrease : (B i j).natAbs < (D i j).natAbs := by
      rw [at_i, Int.mul_comm]
      have h := Int.emod_add_mul_ediv (D i j) (D k j)
      have := Int.emod_nonneg (D i j) nz
      have := Int.emod_lt (D i j) nz
      unfold q
      omega
    change weight rs B j < weight rs D j
    have aux (s : List R) : weight s B j ≤ weight s D j ∧
        (i ∈ s → weight s B j < weight s D j) := by
      induction s with
      | nil => simp [weight]
      | cons r s ih =>
        simp only [weight, List.map_cons, List.sum_cons, List.mem_cons] at *
        by_cases h : r = i
        · subst r; omega
        · rw [away r h]
          grind
    exact (aux rs).2 hi
  · intro l hz r hr
    change B r l = 0
    by_cases h : r = i
    · subst r; rw [at_i, hz i hi, hz k hk]; simp
    · rw [away _ h, hz r hr]

private def prepend {j : C} (s : Step rs D j) (t : Trace rs cs (reduce [s.edit] D)) :
    Trace rs cs D where
  edits := s.edit :: t.edits
  pivots := t.pivots
  tri := t.tri
  active := t.active
  cover := t.cover
  inactive := fun i hi => (t.inactive i hi).trans (s.inactive i hi)
  preserve := fun k h => t.preserve k (s.preserve k h)

private def active (rs : List R) (D : Matrix R C) (j : C) :=
  rs.filter (fun i => decide (D i j ≠ 0))

omit [DecidableEq R] in
private theorem active_iff {i : R} {j : C} :
    i ∈ active rs D j ↔ i ∈ rs ∧ D i j ≠ 0 := by simp [active]

/-- At each column either freeze its sole pivot (if any), or reduce
one of two nonzero entries strictly by taking a Euclidean remainder. -/
def eliminate (rs : List R) (nd : rs.Nodup) (cs : List C) (D : Matrix R C) : Trace rs cs D :=
  match cs with
  | [] => ⟨[], [], trivial, by simp, by simp, fun _ _ => rfl, fun _ h => h⟩
  | j :: js =>
    match h : active rs D j with
    | [] =>
      have hz : ∀ r ∈ rs, D r j = 0 := by
        intro r hr
        have := (active_iff (D := D) (j := j) (i := r) (rs := rs))
        rw [h] at this
        grind
      skip (eliminate rs nd js D) j hz
    | [i] =>
      have hi := active_iff.mp (show i ∈ active rs D j by simp [h])
      have hz : ∀ r ∈ rs.erase i, D r j = 0 := by
        intro r hr
        obtain ⟨ne, mem⟩ := nd.mem_erase_iff.mp hr
        have := (active_iff (D := D) (j := j) (i := r) (rs := rs))
        rw [h] at this
        grind
      pivot nd hi.1 j hi.2 hz (eliminate (rs.erase i) (nd.erase i) js D)
    | i :: k :: tail =>
      have hi := active_iff.mp (show i ∈ active rs D j by simp [h])
      have hk := active_iff.mp (show k ∈ active rs D j by simp [h])
      have ne : i ≠ k := by
        have hn : (active rs D j).Nodup := nd.filter _
        rw [h] at hn
        exact fun eq => (List.nodup_cons.mp hn).1 (by simp [eq])
      let s : Step rs D j :=
        if le : (D k j).natAbs ≤ (D i j).natAbs then subtract hi.1 hk.1 ne hk.2 le
        else subtract hk.1 hi.1 ne.symm hi.2 (by omega)
      prepend s (eliminate rs nd (j :: js) (reduce [s.edit] D))
termination_by (cs.length, match cs with | [] => 0 | j :: _ => weight rs D j)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.right _ s.shrinks

def echelon (rs : List R) (cs : List C) (D : Matrix R C)
    (nr : rs.Nodup) (nc : cs.Nodup) (fr : ∀ r, r ∈ rs) (fc : ∀ j, j ∈ cs) : Echelon cs D :=
  let t := eliminate rs nr cs D
  ⟨t.edits, t.pivots, nc, t.tri, by
    intro i
    rcases t.cover i (fr i) with h | h
    · exact .inl h
    · exact .inr (funext fun j => h j (fc j))⟩

end Canon.Torus
