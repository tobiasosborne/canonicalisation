import Canon.Linear.Dimension

/-!
# Executable sparse substitutions and separation

The same merge is used for exact normal forms and for the modular rank
test. Its evaluation lemma does not need a sortedness assumption.
-/
namespace Canon.Linear

abbrev Entries (α : Type) := List (Nat × α)

def keep {α : Type} [Zero α] [DecidableEq α] (i : Nat) (x : α) (r : Entries α) :=
  if x = 0 then r else (i,x) :: r

def merge {α : Type} [Zero α] [DecidableEq α] (plus : α → α → α) :
    Entries α → Entries α → Entries α
  | [], s => s
  | t :: ts, [] => t :: ts
  | t :: ts, u :: us =>
    if t.1 < u.1 then t :: merge plus ts (u :: us)
    else if u.1 < t.1 then u :: merge plus (t :: ts) us
    else keep t.1 (plus t.2 u.2) (merge plus ts us)
termination_by r s => r.length + s.length
decreasing_by all_goals simp <;> omega

theorem eval_merge (r s : Row) (f : Values) :
    eval (merge (· + ·) r s) f = eval r f + eval s f := by
  induction r, s using merge.induct (α := Rat) with
  | case1 => rw [merge, eval_nil]; grind
  | case2 => rw [merge, eval_nil]; grind
  | case3 _ _ _ _ lt ih => rw [merge, ite_eq_left lt]; simp only [eval_cons, ih]; grind
  | case4 _ _ _ _ ge lt ih =>
    rw [merge, ite_eq_right ge, ite_eq_left lt]; simp only [eval_cons, ih]; grind
  | case5 t _ u _ ge le ih =>
    have e : t.1 = u.1 := by omega
    rw [merge, ite_eq_right ge, ite_eq_right le, keep, eval_cons, eval_cons]
    split <;> simp only [eval_cons, ih, e] <;> grind

/-- Each column is replaced once. A missing column is free. -/
def normal (T : Table) : Row → Row
  | [] => []
  | t :: r => merge (· + ·) (scale t.2 (image T t.1)) (normal T r)

theorem eval_normal (T : Table) (r : Row) (f : Values) :
    eval (normal T r) f = eval r (lift T f) := by
  induction r with
  | nil => rfl
  | cons t r ih => rw [normal, eval_merge, eval_scale, ih]; rfl

variable {T : Table} {n i : Nat} {S : List Row} {r s : Row}

/-- Vanishing of a computed normal form proves the equation on all
assignments, even when the certificate has yet to establish rank. -/
theorem vanishes (h : normal T r = []) (f : Values) : eval r (lift T f) = 0 := by
  rw [← eval_normal, h, eval_nil]

def ordered : Row → Bool
  | [] => true
  | t :: ts => t.2 != 0 && (match ts with
    | [] => true
    | u :: _ => decide (t.1 < u.1)) && ordered ts

theorem ordered_cons {q : Rat} (h : ordered ((i,q) :: r)) :
    q ≠ 0 ∧ (∀ t ∈ r, i < t.1) ∧ ordered r := by
  induction r generalizing i q with
  | nil => simpa [ordered] using h
  | cons t r ih =>
    obtain ⟨j,a⟩ := t
    rw [ordered] at h
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    have tail : ordered ((j,a) :: r) := h.2
    exact ⟨h.1.1,List.forall_mem_cons.mpr ⟨h.1.2, fun u hu =>
      Nat.lt_trans h.1.2 ((ih tail).2.1 u hu)⟩, tail⟩

theorem ordered_mk {q : Rat} (nz : q ≠ 0) (gt : ∀ t ∈ r, i < t.1) (hr : ordered r) :
    ordered ((i,q)::r) := by
  cases r with
  | nil => simp [ordered, nz]
  | cons t ts =>
    rw [ordered]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr nz,decide_eq_true (gt t List.mem_cons_self)⟩, hr⟩

theorem merge_keys {α : Type} [Zero α] [DecidableEq α] (plus : α → α → α)
    (P : Nat → Prop) (a b : Entries α) (ha : ∀ t ∈ a, P t.1) (hb : ∀ t ∈ b, P t.1) :
    ∀ t ∈ merge plus a b, P t.1 := by
  induction a, b using merge.induct with
  | case1 => rw [merge]; exact hb
  | case2 => rw [merge]; exact ha
  | case3 _ _ _ _ lt ih =>
    rw [merge, ite_eq_left lt, List.forall_mem_cons]
    exact ⟨ha _ List.mem_cons_self, ih (List.forall_mem_cons.mp ha).2 hb⟩
  | case4 _ _ _ _ ge lt ih =>
    rw [merge, ite_eq_right ge, ite_eq_left lt, List.forall_mem_cons]
    exact ⟨hb _ List.mem_cons_self, ih ha (List.forall_mem_cons.mp hb).2⟩
  | case5 t _ _ _ ge le ih =>
    rw [merge, ite_eq_right ge, ite_eq_right le, keep]
    have tail := ih (List.forall_mem_cons.mp ha).2 (List.forall_mem_cons.mp hb).2
    split
    · exact tail
    · exact List.forall_mem_cons.mpr ⟨ha t List.mem_cons_self, tail⟩

private theorem after_head {t : Nat × Rat} (hr : ordered (t :: r)) (lt : i < t.1) :
    ∀ u ∈ t :: r, i < u.1 := List.forall_mem_cons.mpr
  ⟨lt, fun _ h => Nat.lt_trans lt ((ordered_cons hr).2.1 _ h)⟩

theorem ordered_merge (hr : ordered r) (hs : ordered s) : ordered (merge (· + ·) r s) := by
  induction r, s using merge.induct with
  | case1 => rw [merge]; exact hs
  | case2 => rw [merge]; exact hr
  | case3 t _ _ _ lt ih =>
    rw [merge, ite_eq_left lt]
    obtain ⟨nz,gt,tail⟩ := ordered_cons hr
    exact ordered_mk nz (merge_keys _ (t.1 < ·) _ _ gt (after_head hs lt)) (ih tail hs)
  | case4 _ _ u _ ge lt ih =>
    rw [merge, ite_eq_right ge, ite_eq_left lt]
    obtain ⟨nz,gt,tail⟩ := ordered_cons hs
    exact ordered_mk nz (merge_keys _ (u.1 < ·) _ _ (after_head hr lt) gt) (ih hr tail)
  | case5 t _ u _ ge le ih =>
    rw [merge, ite_eq_right ge, ite_eq_right le, keep]
    obtain ⟨_,gt,ar⟩ := ordered_cons hr
    obtain ⟨_,gu,as'⟩ := ordered_cons hs
    have e : u.1 = t.1 := by omega
    rw [e] at gu
    split
    · exact ih ar as'
    · rename_i nz
      exact ordered_mk nz (merge_keys _ (t.1 < ·) _ _ gt gu) (ih ar as')

theorem ordered_scale {q : Rat} (nz : q ≠ 0) (hr : ordered r) : ordered (scale q r) := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨ne, gt, tail⟩ := ordered_cons hr
    refine ordered_mk (q := q * t.2) (i := t.1) (by grind) ?_ (ih tail)
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact gt v hv

def Sorted (T : Table) := ∀ (i : Nat) r, T[i]? = some r → ordered r

theorem ordered_normal (ht : Sorted T) (hr : ordered r) : ordered (normal T r) := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    have h := ordered_cons hr
    rw [normal]
    refine ordered_merge (ordered_scale h.1 ?_) (ih h.2.2)
    cases e : T[t.1]? with
    | none => simp [image, e, ordered]
    | some s => simpa [image, e] using ht _ _ e

private theorem leading {q : Rat} (h : ordered ((i,q) :: r)) :
    eval ((i,q) :: r) (unit i) = q := by
  have rest : eval r (unit i) = 0 := eval_zero fun t ht =>
    ite_eq_right (Nat.ne_of_lt ((ordered_cons h).2.1 _ ht))
  simp [unit, rest, Rat.add_zero] at *

private theorem le_lead {a b : Rat} {j : Nat} (hr : ordered ((i,a) :: r))
    (hs : ordered ((j,b) :: s)) (e : eval ((i,a)::r) = eval ((j,b)::s)) : j ≤ i := by
  apply Nat.le_of_not_gt
  intro lt
  have z : eval ((j,b)::s) (unit i) = 0 :=
    eval_zero (List.forall_mem_cons.mpr ⟨ite_eq_right (Nat.ne_of_lt lt), fun t ht =>
      ite_eq_right (Nat.ne_of_lt (Nat.lt_trans lt ((ordered_cons hs).2.1 _ ht)))⟩)
  rw [← e, leading hr] at z
  exact (ordered_cons hr).1 z

theorem ordered_unique (hr : ordered r) (hs : ordered s) (e : eval r = eval s) : r = s := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons t s => exact absurd ((leading hs).symm.trans (congrFun e.symm _)) (ordered_cons hs).1
  | cons t r ih =>
    obtain ⟨i,a⟩ := t
    cases s with
    | nil => exact absurd ((leading hr).symm.trans (congrFun e _)) (ordered_cons hr).1
    | cons u s =>
      obtain ⟨j,b⟩ := u
      have eq := Nat.le_antisymm (le_lead hs hr e.symm) (le_lead hr hs e)
      subst j
      have same := (leading hr).symm.trans ((congrFun e _).trans (leading hs))
      subst b
      congr 1
      refine ih (ordered_cons hr).2.2 (ordered_cons hs).2.2 (funext fun f => ?_)
      have := congrFun e f
      simp only [eval_cons] at this
      grind

theorem Exact.normal_iff (h : Exact n S T) (r s : Row) :
    Equivalent S r s ↔ ∀ i, coeff (normal T r) i = coeff (normal T s) i := by
  rw [h.equivalent]
  simp only [← eval_normal]
  exact ⟨fun e i => e (unit i), fun e => congrFun (coeff_ext e)⟩

theorem Exact.list_iff (h : Exact n S T) (hr : ordered (normal T r)) (hs : ordered (normal T s)) :
    Equivalent S r s ↔ normal T r = normal T s := by
  rw [h.normal_iff]
  exact ⟨fun e => ordered_unique hr hs (coeff_ext e), fun e => by rw [e]; simp⟩

theorem Exact.separator (h : Exact n S T)
    (diff : coeff (normal T r) i ≠ coeff (normal T s) i) :
    Models S (lift T (unit i)) ∧ eval r (lift T (unit i)) ≠ eval s (lift T (unit i)) :=
  ⟨h.models _, by rw [← eval_normal, ← eval_normal]; exact diff⟩

end Canon.Linear
