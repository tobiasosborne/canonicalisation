import Canon.Glued.Actions
import Canon.QuarticCheck.Lift

/-!
# Forgetting and restoring an ordered cut

Inside the global flag group, the product of piece groups is the subgroup
preserving both internal wirings and the partition. The stabiliser of the
connecting wires inside this product is exactly the cut-preserving subgroup
of the closed matching.
-/

namespace Canon.Glued
open Composition Chain QuarticCheck Matching
open CycleSymmetry (Bij Size)

variable {n : Nat} {C : Side n} {M N : Matching n} {g h : Move n}

/-- Restrict a side-preserving permutation, extending it by the identity. -/
def restrictSide (p : Preserves C g) : Move n where
  push := tab fun s => if C (vertex s) then g s else s
  pull := tab fun s => if C (vertex s) then g.inv s else s
  pull_push s := by
    rw [tab_apply, tab_apply]
    cases hs : C (vertex s) <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false,
      p.slot, Move.inv_apply_apply]
  push_pull s := by
    rw [tab_apply, tab_apply]
    cases hs : C (vertex s) <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false,
      p.inv.slot, Move.apply_inv_apply]
  push_block s := by
    rw [tab_apply, tab_apply, vertex_slot]
    split <;> simp
  pull_block s := by
    rw [tab_apply, tab_apply, vertex_slot]
    split <;> simp

theorem restrict_apply (p : Preserves C g) (s : Slot n) :
    restrictSide p s = if C (vertex s) then g s else s := tab_apply _ _

/-- Symmetries of the two disconnected open pieces with free boundaries. -/
structure Pair (M : Matching n) (C : Side n) (g : Move n) : Prop where
  sides : Preserves C g
  left : ∀ s, internal M C (g s) = g (internal M C s)
  right : ∀ s, internal M (other C) (g s) = g (internal M (other C) s)

theorem Pair.other (p : Pair M C g) : Pair M (other C) g :=
  ⟨p.sides.other, p.right, by rw [other_other]; exact p.left⟩

theorem Pair.left_piece (p : Pair M C g) : (piece M C).Fix (restrictSide p.sides) := by
  refine piece_iff.mpr ⟨fun s => ?_, fun s hs => by rw [restrict_apply, hs]; rfl⟩
  have within : C (vertex (internal M C s)) = C (vertex s) := by
    cases hs : C (vertex s) <;> cases ht : C (vertex (M s)) <;> simp [internal, hs, ht]
  rw [restrict_apply, restrict_apply, within]
  split
  · exact p.left s
  · rfl

theorem pair_left (p : (piece M C).Fix g) : Pair M C g := by
  have sides := side_of_piece p
  refine ⟨sides, (piece_iff.mp p).1, fun s => ?_⟩
  cases hs : C (vertex s) with
  | true => simp only [internal, other, sides.slot, hs, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ite_false]
  | false =>
    rw [external_fixed p _ hs]
    have h : C (vertex (internal M (other C) s)) = false := by
      cases ht : C (vertex (M s)) <;> simp [internal, other, hs, ht]
    exact (external_fixed p _ h).symm

theorem pair_subgroup (M : Matching n) (C : Side n) : IsSubgroup (moves n) (Pair M C) := by
  refine ⟨⟨fun v => by simp [moves], fun s => by simp [moves], fun s => by simp [moves]⟩, ?_, ?_⟩
  · intro g h hg hh
    change Pair M C (h.mul g)
    exact ⟨hh.sides.mul hg.sides, fun s => by rw [Move.mul_apply, hh.left, hg.left, Move.mul_apply],
      fun s => by rw [Move.mul_apply, hh.right, hg.right, Move.mul_apply]⟩
  · intro g hg
    change Pair M C g.inv
    refine ⟨hg.sides.inv, fun s => g.inj ?_, fun s => g.inj ?_⟩
    · rw [← hg.left, Move.apply_inv_apply, Move.apply_inv_apply]
    · rw [← hg.right, Move.apply_inv_apply, Move.apply_inv_apply]

theorem combine (a : (piece M C).Fix g) (b : (piece M (other C)).Fix h) :
    Pair M C (h.mul g) :=
  (pair_subgroup M C).mul (pair_left a) (by simpa using (pair_left b).other)

theorem combine_left (a : (piece M C).Fix g) (b : (piece M (other C)).Fix h) :
    restrictSide (combine a b).sides = g := by
  apply Move.ext
  intro s
  rw [restrict_apply, Move.mul_apply]
  cases hs : C (vertex s) with
  | true => exact external_fixed b (g s) (by simp only [other, (side_of_piece a).slot, hs]; rfl)
  | false => exact (external_fixed a _ hs).symm

theorem combine_right (a : (piece M C).Fix g) (b : (piece M (other C)).Fix h) :
    restrictSide (combine a b).sides.other = h := by
  apply Move.ext
  intro s
  rw [restrict_apply, Move.mul_apply, other]
  cases hs : C (vertex s) with
  | true => exact (external_fixed b _ (by simp [other, hs])).symm
  | false => rw [external_fixed a _ hs]; rfl

/-- The factorisation is exact. Each flag and its sign come from a unique side. -/
def product (M : Matching n) (C : Side n) :
    Bij {g // Pair M C g} ({g // (piece M C).Fix g} × {g // (piece M (other C)).Fix g}) where
  toFun g := (⟨_, g.property.left_piece⟩, ⟨_, g.property.other.left_piece⟩)
  inv q := ⟨_, combine q.1.property q.2.property⟩
  left g := by
    apply Subtype.ext
    apply Move.ext
    intro s
    change ((restrictSide g.property.sides.other).mul (restrictSide g.property.sides)) s = g.val s
    rw [Move.mul_apply, restrict_apply, restrict_apply]
    cases hs : C (vertex s) <;> simp only [other, hs, Bool.not_true, Bool.not_false, ite_true,
      Bool.false_eq_true, ite_false, g.property.sides.slot]
  right q := Prod.ext (Subtype.ext (combine_left q.1.property q.2.property))
    (Subtype.ext (combine_right q.1.property q.2.property))

theorem carry_bridge (p : Preserves C g) (e : Maps g M N) :
    carry g (bridge M C) = bridge N C := by
  refine carry_iff.mpr fun s => ?_
  rw [bridge, e, p.slot, p.slot, bridge]
  split <;> rfl

theorem carry_internal (p : Preserves C g) (e : Maps g M N) :
    carry g (internal M C) = internal N C := by
  refine carry_iff.mpr fun s => ?_
  rw [internal, e, p.slot, p.slot, internal]
  split <;> rfl

/-- The stabiliser of one joining, including both hidden kernels. -/
theorem marked_pair_iff : (marked M C).Fix g ↔ Pair M C g ∧ carry g (bridge M C) = bridge M C := by
  rw [marked_iff]
  constructor
  · rintro ⟨e, p⟩
    exact ⟨⟨p, carry_iff.mp (carry_internal p e), carry_iff.mp (carry_internal p.other e)⟩,
      carry_bridge p e⟩
  · rintro ⟨pair, same⟩
    refine ⟨carry_iff.mp ?_, pair.sides⟩
    have eq := carry_close g (internal M C) (internal M (other C)) (bridge M C)
    rw [close_split, carry_iff.mpr pair.left, carry_iff.mpr pair.right, same, close_split] at eq
    exact eq

section Orbit

variable {G X : Type} {K : Group G} {H J : G → Prop} {k m r : Nat}

/-- A checked order quotient counts distinct images, with no freeness
assumption. The fibre over any image is a translate of the stabiliser. -/
theorem image_index (A : RightAction K X) (x : X) (sub : IsSubgroup K H)
    (card : Size {g // H g} k) (fixed : Size {g // J g} m)
    (fix : ∀ g, J g ↔ H g ∧ A.act x g = x) :
    ∃ r, Size {y // ∃ g, H g ∧ A.act x g = y} r ∧ r * m = k := by
  let f (g : {g // H g}) := A.act x g.val
  have fibre (a : {g // H g}) : Size {b // f b = f a} m := by
    refine CycleSymmetry.Size.via ?_ fixed
    refine
      { toFun := fun b => ⟨K.mul b.val.val (K.inv a.val),
          (fix _).mpr ⟨sub.mul b.val.property (sub.inv a.property),
          relative_transport.mp b.property⟩⟩
        inv := fun j => ⟨⟨K.mul j.val a.val, sub.mul ((fix _).mp j.property).1 a.property⟩, ?_⟩
        left := fun b => Subtype.ext (Subtype.ext ?_)
        right := fun j => Subtype.ext ?_ }
    · change A.act x (K.mul j.val a.val) = A.act x a.val
      rw [← A.act_mul, ((fix _).mp j.property).2]
    · change K.mul (K.mul b.val.val (K.inv a.val)) a.val = b.val.val
      rw [K.mul_assoc, K.inv_mul, K.mul_one]
    · change K.mul (K.mul j.val a.val) (K.inv a.val) = j.val
      rw [K.mul_assoc, K.mul_inv, K.mul_one]
  obtain ⟨p, hp, mass⟩ := Size.image f card fibre
  refine ⟨p, ?_, mass⟩
  exact CycleSymmetry.Size.via
    ⟨fun y => ⟨y.val, let ⟨g, hg, p⟩ := y.property; ⟨⟨g, hg⟩, p⟩⟩,
      fun y => ⟨y.val, let ⟨g, p⟩ := y.property; ⟨_, g.property, p⟩⟩,
      fun _ => rfl, fun _ => rfl⟩ hp

theorem images (A : RightAction K X) (x : X) (sub : IsSubgroup K H)
    (card : Size {g // H g} k) (fixed : Size {g // J g} m)
    (fix : ∀ g, J g ↔ H g ∧ A.act x g = x) (eq : r * m = k) :
    Size {y // ∃ g, H g ∧ A.act x g = y} r := by
  obtain ⟨p, hp, mass⟩ := image_index A x sub card fixed fix
  have pos : 0 < m := by
    obtain ⟨e⟩ := fixed
    exact Nat.zero_lt_of_lt (e ⟨_, (fix _).mpr ⟨sub.one, A.act_one x⟩⟩).isLt
  have er := Nat.eq_of_mul_eq_mul_right pos (eq.trans mass.symm)
  rw [er]
  exact hp

end Orbit

def onLegs (n : Nat) : RightAction (moves n) (List (Slot n)) where
  act s g := s.map fun i => g i
  act_one s := by simp [moves]
  act_mul s g h := by simp [moves, List.map_map, Function.comp_def]

def onCuts (n : Nat) : RightAction (moves n) (Side n) where
  act C g := moveSide g C
  act_one C := funext fun v => show C ((Move.one n).inv.on v) = C v by
    rw [show (Move.one n).inv = Move.one n from Move.ext fun _ => rfl, Move.on_one]
  act_mul C g h := (moveSide_mul h g C).symm

def onWirings (n : Nat) : RightAction (moves n) (Slot n → Slot n) where
  act F g := carry g F
  act_one F := funext fun s => by
    change carry (Move.one n) F s = F s
    rw [carry, show (Move.one n).inv = Move.one n from Move.ext fun _ => rfl,
      Move.one_apply, Move.one_apply]
  act_mul F g h := funext fun s => by
    change carry h (carry g F) s = carry (h.mul g) F s
    rw [carry, carry, carry, Move.mul_apply,
      show (h.mul g).inv = g.inv.mul h.inv from Move.ext fun _ => rfl, Move.mul_apply]

variable {lhs rhs full mark kernelSize imagesCount : Nat}

/-- Effects on the complete list of legs are in bijection with the induced
boundary permutations by the fixed increasing numbering. -/
abbrev Effects (M : Matching n) (C : Side n) :=
  {y // ∃ g, (piece M C).Fix g ∧ (onLegs n).act (legs M C) g = y}

theorem image_size (a : Size {g // (piece M C).Fix g} lhs)
    (b : Size {g // (kernel M C).Fix g} kernelSize)
    (eq : imagesCount * kernelSize = lhs) : Size (Effects M C) imagesCount := by
  refine images (onLegs n) (legs M C) (piece M C).subgroup a b (fun g => ?_) eq
  rw [kernel_iff]
  change _ ↔ _ ∧ (legs M C).map (fun s => g s) = legs M C
  exact and_congr_right' (by
    conv => rhs; rhs; rw [← List.map_id (legs M C)]
    rw [List.map_inj_left]
    rfl)

/-- Positions of this ordered cut on the fixed closed graph. -/
abbrev Placements (M : Matching n) (C : Side n) :=
  {Y // ∃ g, (whole M).Fix g ∧ moveSide g C = Y}

theorem placement_size (a : Size {g // (whole M).Fix g} full)
    (b : Size {g // (marked M C).Fix g} mark) (eq : imagesCount * mark = full) :
    Size (Placements M C) imagesCount :=
  images (onCuts n) C (whole M).subgroup a b
    (fun _ => marked_iff.trans (and_congr whole_iff.symm moveSide_iff.symm)) eq

/-- Distinct boundary matchings obtained by actual symmetries of the two
pieces. This can be strictly smaller than the factorial of the leg count. -/
abbrev Matchings (M : Matching n) (C : Side n) :=
  {Y // ∃ g, Pair M C g ∧ carry g (bridge M C) = Y}

theorem matching_size (a : Size {g // (piece M C).Fix g} lhs)
    (b : Size {g // (piece M (other C)).Fix g} rhs)
    (c : Size {g // (marked M C).Fix g} mark)
    (eq : imagesCount * mark = lhs * rhs) : Size (Matchings M C) imagesCount :=
  images (onWirings n) (bridge M C) (pair_subgroup M C)
    (CycleSymmetry.Size.via (product M C) (CycleSymmetry.Size.prod a b))
    c (fun _ => marked_pair_iff) eq

/-- Full scalar orbit of the caller's mate word. -/
theorem orbit_size (card : Size {g // (whole M).Fix g} full) (eq : imagesCount * full = moveCount n) :
    Size {N // Same M N} imagesCount := by
  have size : Size (Aut M) full := CycleSymmetry.Size.via
    ⟨fun g => ⟨_, whole_iff.mpr g.property⟩, fun g => ⟨_, whole_iff.mp g.property⟩,
      fun _ => rfl, fun _ => rfl⟩ card
  obtain ⟨r, hr, mass⟩ := QuarticCheck.orbit_size M size
  have pos : 0 < full := by
    obtain ⟨e⟩ := size
    exact Nat.zero_lt_of_lt (e (Aut.one M)).isLt
  rwa [Nat.eq_of_mul_eq_mul_right pos (eq.trans mass.symm)]

end Canon.Glued
