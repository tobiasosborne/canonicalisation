import Canon.Linear.Rank

/-!
# Solutions and the column filtration

Coordinates before a cut see exactly the quotient of that part of the
presentation by all consequences supported there. This includes hidden
consequences obtained by cancelling terms above the cut.
-/
namespace Canon.Linear
open QuarticCheck Quartic.Compact

variable {n k : Nat} {T U : Table} {S D : List Row}

def Solutions (n : Nat) (S : List Row) (f : Values) :=
  Models S f ∧ ∀ i, n ≤ i → f i = 0

theorem solution_space (n : Nat) (S : List Row) : Subspace (Solutions n S) where
  zero := ⟨fun _ _ => eval_zero fun _ _ => rfl, fun _ _ => rfl⟩
  add {f g} hf hg := by
    refine ⟨fun r hr => ?_, fun i hi => by simp only [hf.2 i hi, hg.2 i hi]; grind⟩
    rw [← show eval r f + eval r g = 0 by rw [hf.1 r hr, hg.1 r hr]; grind]
    unfold eval
    rw [← lsum_add]
    exact lsum_congr fun _ _ => by grind
  smul q {f} hf := by
    refine ⟨fun r hr => ?_, fun i hi => by simp only [hf.2 i hi]; grind⟩
    rw [← show q * eval r f = 0 by rw [hf.1 r hr]; grind]
    unfold eval
    rw [← lsum_mul]
    exact lsum_congr fun _ _ => by grind

theorem Reduced.images (shape : Reduced n T) (i : Nat) (hi : i < k) :
    ∀ t ∈ image T i, t.1 ∈ free k T := by
  intro t ht
  cases e : T[i]? with
  | none => simp [image, e] at ht; subst t; exact mem_free.mpr ⟨hi, e⟩
  | some r =>
    have h := (shape _ _ e).2 t (by simpa [image, e] using ht)
    exact mem_free.mpr ⟨Nat.lt_trans h.1 hi, h.2⟩

theorem Exact.coordinates (h : Exact n S T) :
    Coordinates (Solutions n S) fun (i : Fin (free n T).length) (f : Values) => f (free n T)[i] := by
  let l := free n T
  have nd : l.Nodup := List.nodup_range.filter _
  intro q
  let a (i : Nat) := if hi : i ∈ l then q ⟨l.idxOf i, List.idxOf_lt_length_iff.mpr hi⟩ else 0
  have value (j : Fin l.length) : lift T a l[j] = q j := by
    have mem : l[j] ∈ l := List.getElem_mem _
    rw [lift_free (mem_free.mp mem).2]
    unfold a
    rw [dite_eq_left mem]
    exact congrArg q (Fin.ext (nd.idxOf_getElem j.val j.isLt))
  have sol : Solutions n S (lift T a) := by
    refine ⟨h.models _, fun i hi => ?_⟩
    have e : T[i]? = none := by
      cases eq : T[i]? with
      | none => rfl
      | some r => exact absurd (h.shape _ _ eq).1 (by omega)
    rw [lift_free e]
    exact dite_eq_right fun mem => absurd (mem_free.mp mem).1 (by omega)
  refine ⟨lift T a, sol, value, fun g hg eg => funext fun i => ?_⟩
  by_cases lt : i < n
  · rw [← h.fixed hg.1, ← h.fixed sol.1]
    refine eval_congr fun t ht => ?_
    obtain ⟨j, eq⟩ := List.mem_iff_get.mp (h.shape.images i lt t ht)
    rw [← eq]
    exact (eg j).trans (value j).symm
  · exact (hg.2 i (by omega)).trans (sol.2 i (by omega)).symm

theorem Exact.nullity (h : Exact n S T) :
    HasDim (Solutions n S) (free n T).length := by
  have dim := h.coordinates.dim (solution_space n S)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (List.nodup_finRange _) List.mem_finRange
  simpa using dim

/-- If the lower equations are included in the mixed ones, any extra
pivot below the cut is an extra lower relation. Equal dimensions exclude
all such relations, including combinations through higher columns. -/
theorem Exact.no_extra (h : Exact k D U) (mixed : Exact n S T)
    (inc : ∀ a, Span D a → Span S a)
    (count : (free k U).length = (free k T).length)
    {r s : Row} (hr : Bounded k r) (hs : Bounded k s) :
    Equivalent S r s ↔ Equivalent D r s := by
  have sub : free k T ⊆ free k U := by
    intro i hi
    have e := mem_free.mp hi
    refine mem_free.mpr ⟨e.1, ?_⟩
    exact Classical.byContradiction fun ne => h.pivot_unique mixed inc ne e.2
  have same : free k U ⊆ free k T := by
    intro i hi
    apply Classical.byContradiction
    intro absent
    have nd : (free k T).Nodup := List.nodup_range.filter _
    have big := (List.nodup_cons.mpr ⟨absent, nd⟩).length_le_of_subset
      (l₂ := free k U) fun j hj => (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (fun h => sub h)
    rw [List.length_cons, count] at big
    omega
  constructor
  · intro e
    rw [h.equivalent]
    intro f
    have agrees (i : Nat) (hi : i < k) : lift T f i = lift U f i := by
      have model : Models D (lift T f) := fun _ hd => (inc _ (.row hd)).vanish (mixed.models f)
      conv => lhs; rw [← h.fixed model]
      exact eval_congr fun t ht =>
        lift_free (mem_free.mp (same (h.shape.images i hi t ht))).2 _
    exact (eval_congr (fun t ht => (agrees _ (hr t ht)).symm)).trans
      (((mixed.equivalent r s).mp e f).trans (eval_congr (fun t ht => agrees _ (hs t ht))))
  · exact inc _

end Canon.Linear
