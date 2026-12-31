import Canon.Glued.Check

/-!
# The boundary intersection and both kernels

Use the right legs in their given order as coordinates for a common
permutation. The equation on left legs is b(f(s)) = f(a(s)).
-/
namespace Canon.Glued

open QuarticCheck Matching
open CycleSymmetry (Bij Size)

variable {n : Nat} {C : Side n} {M : Matching n} {g h : Move n}

/-- Compatibility on one side suffices, since every joining is complete. -/
theorem Pair.marked_iff_legs (p : Pair M C g) :
    (marked M C).Fix g ↔ ∀ s ∈ legs M C, M (g s) = g (M s) := by
  refine ⟨fun h s _ => (marked_iff.mp h).1 s, fun e => ?_⟩
  refine marked_iff.mpr ⟨fun s => ?_, p.sides⟩
  have inside {D : Side n} (q : Pair M D g)
      (hs : D (vertex s) = true) (ht : D (vertex (M s)) = true) : M (g s) = g (M s) := by
    have eq := on_internal q.left_piece hs ht
    rwa [restrict_apply, restrict_apply, ite_eq_left hs, ite_eq_left ht] at eq
  cases hs : C (vertex s) <;> cases ht : C (vertex (M s))
  · exact inside p.other (by simp [Glued.other, hs]) (by simp [Glued.other, ht])
  · have t := e (M s) (mem_legs.mpr ⟨ht, by rw [M.invol, hs]⟩)
    rw [M.invol] at t
    rw [← t, M.invol]
  · exact e s (mem_legs.mpr ⟨hs, ht⟩)
  · exact inside p hs ht

/-- Every pair of lifts of compatible leg permutations works. -/
theorem compatible_iff (a : (piece M C).Fix g) (b : (piece M (other C)).Fix h) :
    (marked M C).Fix (h.mul g) ↔ ∀ s ∈ legs M C, M (g s) = h (M s) := by
  rw [(combine a b).marked_iff_legs]
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  obtain ⟨hl, hr⟩ := mem_legs.mp hs
  rw [Move.mul_apply, Move.mul_apply, external_fixed a _ hr,
    external_fixed b _ (by simp only [other, (side_of_piece a).slot, hl]; rfl)]

/-- The right boundary image intersected with the transported left image,
represented by the ordered images of all right legs. -/
abbrev Common (M : Matching n) (C : Side n) :=
  {y // ∃ g h, (piece M C).Fix g ∧ (piece M (other C)).Fix h ∧
    (∀ s ∈ legs M C, M (g s) = h (M s)) ∧ (onLegs n).act (legs M (other C)) h = y}

theorem common_iff (y : List (Slot n)) :
    (∃ g h, (piece M C).Fix g ∧ (piece M (other C)).Fix h ∧
      (∀ s ∈ legs M C, M (g s) = h (M s)) ∧ (onLegs n).act (legs M (other C)) h = y) ↔
    ∃ u, (marked M C).Fix u ∧ (onLegs n).act (legs M (other C)) u = y := by
  constructor
  · rintro ⟨g, h, a, b, good, rfl⟩
    refine ⟨_, (compatible_iff a b).mpr good, List.map_congr_left fun s hs => ?_⟩
    change h.mul g s = h s
    rw [Move.mul_apply, external_fixed a _ (by simpa [other] using (mem_legs.mp hs).1)]
  · rintro ⟨u, fix, rfl⟩
    have p := (marked_pair_iff.mp fix).1
    refine ⟨_, _, p.left_piece, p.other.left_piece, fun s hs => ?_,
      List.map_congr_left fun s hs => ?_⟩
    · rw [restrict_apply, restrict_apply, (mem_legs.mp hs).1, (mem_legs.mp (across hs)).1,
        ite_eq_left rfl, ite_eq_left rfl]
      exact (marked_iff.mp fix).1 s
    · change restrictSide p.sides.other s = u s
      rw [restrict_apply, (mem_legs.mp hs).1, ite_eq_left rfl]

/-- The kernel on right legs is the direct product of the pinned groups. -/
def pinnedProduct (M : Matching n) (C : Side n) :
    Bij {g // (marked M C).Fix g ∧ ∀ s ∈ legs M (other C), g s = s}
      ({g // (kernel M C).Fix g} × {g // (kernel M (other C)).Fix g}) where
  toFun g := by
    have p := (marked_pair_iff.mp g.property.1).1
    refine (⟨_, kernel_iff.mpr ⟨p.left_piece, fun s hs => ?_⟩⟩,
      ⟨_, kernel_iff.mpr ⟨p.other.left_piece, fun s hs => ?_⟩⟩)
    · rw [restrict_apply, (mem_legs.mp hs).1, ite_eq_left rfl]
      have e := (marked_iff.mp g.property.1).1 (M s)
      rw [g.property.2 _ (across hs), M.invol] at e
      exact e.symm
    · rw [restrict_apply, (mem_legs.mp hs).1, ite_eq_left rfl, g.property.2 _ hs]
  inv q := by
    have a := (kernel_iff.mp q.1.property).1
    have ha := (kernel_iff.mp q.1.property).2
    have b := (kernel_iff.mp q.2.property).1
    have hb := (kernel_iff.mp q.2.property).2
    refine ⟨_, (compatible_iff a b).mpr (fun s hs => by rw [ha s hs, hb _ (across hs)]),
      fun s hs => ?_⟩
    rw [Move.mul_apply, external_fixed a _ (by simpa [other] using (mem_legs.mp hs).1), hb _ hs]
  left g := Subtype.ext (congrArg (fun u : {u // Pair M C u} => u.val)
    ((product M C).left ⟨_, (marked_pair_iff.mp g.property.1).1⟩))
  right q := Prod.ext (Subtype.ext (combine_left (kernel_iff.mp q.1.property).1
    (kernel_iff.mp q.2.property).1)) (Subtype.ext (combine_right (kernel_iff.mp q.1.property).1
    (kernel_iff.mp q.2.property).1))

theorem marked_order {l r k : Nat} (left : Size {g // (kernel M C).Fix g} l)
    (right : Size {g // (kernel M (other C)).Fix g} r)
    (cut : Size {g // (marked M C).Fix g} k) :
    ∃ d, Size (Common M C) d ∧ k = l * r * d := by
  have pins := CycleSymmetry.Size.via (pinnedProduct M C) (CycleSymmetry.Size.prod left right)
  obtain ⟨d, hd, mass⟩ := image_index (onLegs n) (legs M (other C))
    (marked M C).subgroup cut pins (fun g => by
      change _ ↔ _ ∧ (legs M (other C)).map (fun s => g s) = legs M (other C)
      refine and_congr_right' ?_
      conv => rhs; rhs; rw [← List.map_id (legs M (other C))]
      rw [List.map_inj_left]
      rfl)
  refine ⟨d, CycleSymmetry.Size.via ?_ hd, by rw [Nat.mul_comm, mass]⟩
  exact ⟨fun y => ⟨y.val, (common_iff _).mp y.property⟩,
    fun y => ⟨y.val, (common_iff _).mpr y.property⟩, fun _ => rfl, fun _ => rfl⟩

theorem Verified.boundary {x : Input} {r : Claim n} (v : Verified x C r) :
    ∃ d, Size (Common r.input C) d ∧ r.cut.order = r.left.kernelOrder * r.right.kernelOrder * d :=
  marked_order v.left.pinned.card v.right.pinned.card v.cut.card

end Canon.Glued
