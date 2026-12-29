import Canon.Wiring

/-!
# Counting by bijections

Exact sizes of finite types, listed subsets and uniform fibres. A bijection
with `Fin k` is the only notion of cardinality used here.
-/

namespace Canon.QuarticCheck

open CycleSymmetry (Bij Size)

variable {α β : Type} {k m : Nat}

theorem Size.enumerate (h : Size α k) :
    ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs) ∧ xs.length = k := by
  obtain ⟨e⟩ := h
  refine ⟨(List.finRange k).map e.inv, ?_, ?_, by simp⟩
  · exact (List.nodup_finRange k).map _ fun _ _ ne eq => ne (e.symm.inj eq)
  · exact fun x => List.mem_map.mpr ⟨e x, List.mem_finRange _, e.left x⟩

theorem Size.unique (a : Size α k) (b : Size α m) : k = m := by
  obtain ⟨xs, dx, cx, rfl⟩ := Size.enumerate a
  obtain ⟨ys, dy, cy, rfl⟩ := Size.enumerate b
  exact ((List.perm_ext_iff_of_nodup dx dy).mpr
    (fun x => iff_of_true (cx x) (cy x))).length_eq

/-- A duplicate-free list has as many entries as the subtype it lists. -/
theorem Size.listed {P : α → Prop} {xs : List α} (d : xs.Nodup)
    (mem : ∀ x, x ∈ xs ↔ P x) : Size { x // P x } xs.length := by
  have index (x : { x // P x }) := List.mem_iff_get.mp ((mem x.val).mpr x.property)
  let atIndex (i : Fin xs.length) : { x // P x } := ⟨xs.get i, (mem _).mp (xs.get_mem i)⟩
  let rank (x : { x // P x }) := Classical.choose (index x)
  have spec (x) : xs.get (rank x) = x.val := Classical.choose_spec (index x)
  refine ⟨⟨rank, atIndex, fun x => Subtype.ext (spec x), ?_⟩⟩
  intro i
  exact Fin.ext ((d.getElem_inj (hi := (rank (atIndex i)).isLt) (hj := i.isLt)).mp
    (spec (atIndex i)))

/-- A finite type has a finite subtype for every predicate. -/
theorem Size.sub (h : Size α k) (P : α → Prop) :
    ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ P x) ∧ Size { x // P x } xs.length := by
  classical
  obtain ⟨xs, d, all, _⟩ := Size.enumerate h
  have mem (x : α) : x ∈ xs.filter (fun x => decide (P x)) ↔ P x := by simp [all]
  exact ⟨_, d.filter _, mem, Size.listed (d.filter _) mem⟩

private theorem dedup (l : List α) : ∃ m : List α, m.Nodup ∧ ∀ x, x ∈ m ↔ x ∈ l := by
  classical
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons a l ih =>
    obtain ⟨m, d, mem⟩ := ih
    by_cases h : a ∈ l
    · refine ⟨m, d, fun x => ?_⟩
      rw [mem, List.mem_cons]
      exact ⟨.inr, fun | .inl e => e ▸ h | .inr h => h⟩
    · exact ⟨a :: m, List.nodup_cons.mpr ⟨fun hm => h ((mem a).mp hm), d⟩,
        fun x => by rw [List.mem_cons, List.mem_cons, mem]⟩

/-- If every occupied fibre of `f` has the same size then the image has the
complementary size. -/
theorem Size.image (f : α → β) (hα : Size α k) (fibre : ∀ a, Size { x // f x = f a } m) :
    ∃ r, Size { y // ∃ x, f x = y } r ∧ r * m = k := by
  obtain ⟨xs, _, all, _⟩ := Size.enumerate hα
  obtain ⟨ys, d, mem⟩ := dedup (xs.map f)
  have hy (y : β) : y ∈ ys ↔ ∃ x, f x = y := by
    rw [mem, List.mem_map]
    exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, all x, h⟩⟩
  have hs := Size.listed d hy
  refine ⟨_, hs, Size.unique (CycleSymmetry.Size.prod hs (CycleSymmetry.Size.fin m)) ?_⟩
  have e (y : { y // ∃ x, f x = y }) : Nonempty (Bij { x // f x = y.val } (Fin m)) := by
    obtain ⟨y, a, rfl⟩ := y
    exact fibre a
  let e' (y : { y // ∃ x, f x = y }) := Classical.choice (e y)
  let b : Bij ({ y // ∃ x, f x = y } × Fin m) α :=
    { toFun p := ((e' p.1).inv p.2).val
      inv x := (⟨f x, x, rfl⟩, e' ⟨f x, x, rfl⟩ ⟨x, rfl⟩)
      left := by
        rintro ⟨y, i⟩
        have h : f ((e' y).inv i).val = y.val := ((e' y).inv i).property
        have key : ∀ (z : { y // ∃ x, f x = y }) (hz : z = y),
            (z, e' z ⟨((e' y).inv i).val, by rw [hz]; exact h⟩) = (y, i) := by
          rintro z rfl
          exact Prod.ext rfl ((e' z).right i)
        exact key _ (Subtype.ext h)
      right := fun x => congrArg Subtype.val ((e' ⟨f x, x, rfl⟩).left ⟨x, rfl⟩) }
  exact CycleSymmetry.Size.via b hα

/-- A duplicate-free list that is at least as long as an exhaustive list is
itself exhaustive. -/
theorem covers {xs ys : List α} (d : ys.Nodup) (all : ∀ x, x ∈ xs)
    (len : xs.length ≤ ys.length) (x : α) : x ∈ ys := by
  classical
  have key : ∀ (ys xs : List α), ys.Nodup → (∀ y ∈ ys, y ∈ xs) → xs.length ≤ ys.length →
      ∀ x ∈ xs, x ∈ ys := by
    intro ys
    induction ys with
    | nil =>
      intro xs _ _ len x hx
      rw [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at len
      rwa [len] at hx
    | cons y ys ih =>
      intro xs d sub len x hx
      rw [List.nodup_cons] at d
      have hy := sub y List.mem_cons_self
      by_cases e : x = y
      · exact e ▸ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (ih (xs.erase y) d.2 (fun z hz => ?_) ?_ x ?_)
        · exact (List.mem_erase_of_ne fun e : z = y => d.1 (e ▸ hz)).mpr
            (sub z (List.mem_cons_of_mem _ hz))
        · rw [List.length_erase_of_mem hy]
          rw [List.length_cons] at len
          omega
        · exact (List.mem_erase_of_ne e).mpr hx
  exact key ys xs d (fun y _ => all y) len x (all x)

/-- An injective map of `Fin k` to itself permutes the list of indices. -/
theorem finRange_perm {f : Fin k → Fin k} (inj : Function.Injective f) :
    ((List.finRange k).map f).Perm (List.finRange k) := by
  have d : ((List.finRange k).map f).Nodup :=
    (List.nodup_finRange k).map _ fun _ _ ne eq => ne (inj eq)
  exact (List.perm_ext_iff_of_nodup d (List.nodup_finRange k)).mpr fun x =>
    iff_of_true (covers d List.mem_finRange (by simp) x) (List.mem_finRange x)

end Canon.QuarticCheck
