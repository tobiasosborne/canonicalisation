import Canon.FlagIncidence.Iso
import Canon.QuarticCheck.Count

/-!
# Pinning the open flags

Pinning retains the original flag colour. In particular it works for
isomorphisms of two diagrams, as well as for the boundary kernel of one.
For uniform flag colour zero this is the quartic piece convention.
-/

namespace Canon.FlagIncidence

open Sparse.Coverage
open CycleSymmetry (Bij Size)

variable {k n f m g : Nat} {D : Diagram k n f} {E : Diagram k m g}

namespace Diagram

/-- The order on the boundary is inherited from the slots that are open. -/
def legs (D : Diagram k n f) : List (Fin f) :=
  (List.finRange f).filter fun i => D.mate i == none

@[simp] theorem mem_legs {i : Fin f} : i ∈ D.legs ↔ D.mate i = none := by
  simp [legs]

theorem legs_nodup (D : Diagram k n f) : D.legs.Nodup :=
  (List.nodup_finRange f).filter _

/-- Zero-based rank in the ordered free list. Only used at open flags. -/
def rank (D : Diagram k n f) (i : Fin f) : Nat := D.legs.idxOf i

theorem rank_lt {i : Fin f} (h : D.mate i = none) : D.rank i < D.legs.length :=
  List.idxOf_lt_length_iff.mpr (mem_legs.mpr h)

theorem rank_bound {i : Fin f} (h : D.mate i = none) : D.rank i < f :=
  Nat.lt_of_lt_of_le (rank_lt h)
    (Nat.le_trans (List.length_filter_le _ (List.finRange f)) (Nat.le_of_eq List.length_finRange))

/-- A boundary map on open occurrences can equally act on leg numbers. -/
def numbering (D : Diagram k n f) : Bij {i // D.mate i = none} (Fin D.legs.length) where
  toFun i := ⟨D.rank i.val, rank_lt i.property⟩
  inv j := ⟨D.legs[j.val], mem_legs.mp (List.getElem_mem _)⟩
  left i := Subtype.ext (List.getElem_idxOf (rank_lt i.property))
  right j := Fin.ext (D.legs_nodup.idxOf_getElem _ _)

/-- Encode the leg rank and original colour together. Matched flags keep
their colours, and their mates distinguish them from free ones. -/
def pin (D : Diagram k n f) : Diagram k n f :=
  { D with flagColour := fun i =>
      if D.mate i = none then 1 + (D.rank i + f * D.flagColour i) else D.flagColour i }

end Diagram

private theorem flag_count (b : Bij (Fin f) (Fin g)) : f = g :=
  QuarticCheck.Size.unique (CycleSymmetry.Size.fin f)
    (CycleSymmetry.Size.via b (CycleSymmetry.Size.fin g))

private theorem unpack {i j a b : Nat} (hi : i < f) (hj : j < g) (same : f = g)
    (h : 1 + (i + f * a) = 1 + (j + g * b)) : i = j ∧ a = b := by
  subst g
  have eq := Nat.add_left_cancel h
  have lo := congrArg (· % f) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at lo
  rw [lo] at eq
  exact ⟨lo, Nat.mul_left_cancel (by omega) (Nat.add_left_cancel eq)⟩

namespace Transport

/-- The transport in the two presentations' free-leg numbering. -/
def onLeg (t : Transport D E) : Bij (Fin D.legs.length) (Fin E.legs.length) :=
  (D.numbering.symm.trans t.boundary).trans E.numbering

theorem onLeg_apply (t : Transport D E) (i : Fin f) (hi : D.mate i = none) :
    (t.onLeg (D.numbering ⟨i, hi⟩)).val = E.rank (t.flag i) := by
  simp only [onLeg, Bij.trans, Bij.symm, D.numbering.left]
  rfl

theorem onLeg_eq_iff {t u : Transport D E} : t.onLeg = u.onLeg ↔ t.boundary = u.boundary := by
  constructor
  · intro h
    apply Bij.ext
    intro i
    apply E.numbering.inj
    have e := congrArg (fun b => b.toFun (D.numbering i)) h
    simpa only [onLeg, Bij.trans, Bij.symm, D.numbering.left] using e
  · intro h
    rw [onLeg, onLeg, h]

/-- The same leg number may belong to a different slot in another presentation. -/
def FixesBoundary (t : Transport D E) : Prop :=
  ∀ i, D.mate i = none → E.rank (t.flag i) = D.rank i

theorem fixesBoundary_iff_onLeg (t : Transport D E) :
    t.FixesBoundary ↔ ∀ r, (t.onLeg r).val = r.val := by
  constructor
  · intro h r
    obtain ⟨⟨i, hi⟩, rfl⟩ := (show ∃ i, D.numbering i = r from ⟨_, D.numbering.right r⟩)
    rw [onLeg_apply, h i hi]
    rfl
  · intro h i hi
    rw [← t.onLeg_apply i hi, h]
    rfl

/-- On one presentation rank preservation fixes the open slots pointwise. -/
theorem fixesBoundary_iff (t : Transport D D) :
    t.FixesBoundary ↔ ∀ i, D.mate i = none → t.flag i = i := by
  constructor
  · intro h i hi
    have e : t.boundary ⟨i, hi⟩ = ⟨i, hi⟩ := D.numbering.inj (Fin.ext (h i hi))
    exact congrArg Subtype.val e
  · intro h i hi
    rw [h i hi]

def pin (t : Transport D E) (fix : t.FixesBoundary) : Transport D.pin E.pin where
  vertex := t.vertex
  flag := t.flag
  vertices := t.vertices
  flags i := by
    simp only [Diagram.pin, t.open_iff]
    by_cases h : D.mate i = none
    · simp [h, fix i h, flag_count t.flag, t.flags i]
    · simp [h, t.flags i]
  owner := t.owner
  mate := t.mate

private theorem pin_flags (u : Transport D.pin E.pin) (i : Fin f) :
    D.flagColour i = E.flagColour (u.flag i) ∧ (D.mate i = none → E.rank (u.flag i) = D.rank i) := by
  have h := u.flags i
  have openEq : E.mate (u.flag i) = none ↔ D.mate i = none := u.open_iff i
  simp only [Diagram.pin, openEq] at h
  by_cases e : D.mate i = none
  · rw [ite_eq_left e, ite_eq_left e] at h
    obtain ⟨idx, col⟩ := unpack (Diagram.rank_bound e)
      (Diagram.rank_bound (openEq.mpr e)) (flag_count u.flag) h
    exact ⟨col, fun _ => idx.symm⟩
  · rw [ite_eq_right e, ite_eq_right e] at h
    exact ⟨h, fun q => (e q).elim⟩

def unpin (u : Transport D.pin E.pin) : Transport D E where
  vertex := u.vertex
  flag := u.flag
  vertices := u.vertices
  flags i := (pin_flags u i).1
  owner := u.owner
  mate := u.mate

theorem unpin_fixes (u : Transport D.pin E.pin) : u.unpin.FixesBoundary :=
  fun i => (pin_flags u i).2

end Transport

def pinBij (D : Diagram k n f) (E : Diagram k m g) :
    Bij (Transport D.pin E.pin) {t : Transport D E // t.FixesBoundary} where
  toFun u := ⟨u.unpin, u.unpin_fixes⟩
  inv t := t.val.pin t.property
  left _ := rfl
  right _ := rfl

/-- The exact extra condition on a sparse isomorphism between pinned graphs. -/
theorem pin_iso_iff {p : Nat → Nat} :
    Iso D.pin.graph E.pin.graph p ↔ Iso D.graph E.graph p ∧
      ∀ i j, D.mate i = none → p (n + i.val) = m + j.val → E.rank j = D.rank i := by
  rw [iso_iff, iso_iff]
  constructor
  · rintro ⟨u, h⟩
    refine ⟨⟨u.unpin, h⟩, fun i j e image => ?_⟩
    rw [← h _ (by omega), u.push_flag] at image
    rw [← show u.flag i = j from Fin.ext (Nat.add_left_cancel image)]
    exact u.unpin_fixes i e
  · rintro ⟨⟨t, h⟩, fixed⟩
    have fix : t.FixesBoundary := by
      intro i e
      exact fixed i _ e ((h _ (by omega)).symm.trans (t.push_flag i))
    exact ⟨t.pin fix, h⟩

private theorem same_boundary (a t : Transport D D) :
    (t.trans a.symm).FixesBoundary ↔ t.boundary = a.boundary := by
  rw [Transport.fixesBoundary_iff]
  constructor
  · intro h
    apply Bij.ext
    intro i
    apply Subtype.ext
    change t.flag i.val = a.flag i.val
    have e : a.flag.inv (t.flag i.val) = i.val := h _ i.property
    exact (a.flag.right _).symm.trans (congrArg a.flag.toFun e)
  · intro h i hi
    have e : t.flag i = a.flag i :=
      congrArg Subtype.val (congrArg (fun b => b.toFun ⟨i, hi⟩) h)
    change a.flag.inv (t.flag i) = i
    rw [e, a.flag.left]

/-- Every realised boundary permutation has exactly the pinned group
order many lifts. This includes the case of no free legs. -/
def boundaryFibre (a : Transport D D) :
    Bij {t : Transport D D // t.boundary = a.boundary} (Transport D.pin D.pin) :=
  let b : Bij {t : Transport D D // t.boundary = a.boundary}
      {t : Transport D D // t.FixesBoundary} :=
    { toFun t := ⟨t.val.trans a.symm, (same_boundary _ _).mpr t.property⟩
      inv t := ⟨t.val.trans a, (same_boundary _ _).mp (by
        rw [show (t.val.trans a).trans a.symm = t.val from a.routes.left t.val]
        exact t.property)⟩
      left t := Subtype.ext (a.routes.right t.val)
      right t := Subtype.ext (a.routes.left t.val) }
  b.trans (pinBij D D).symm

/-- Exact image order from two graph orders, without forgetting the
kernel of the action on the free legs. -/
theorem boundary_order {s b : Nat} (total : Size (GraphMap D D) s)
    (kernel : Size (GraphMap D.pin D.pin) b) :
    ∃ r, Size {p // ∃ t : Transport D D, t.boundary = p} r ∧ r * b = s :=
  QuarticCheck.Size.image Transport.boundary (size_iff.mpr total)
    (fun a => CycleSymmetry.Size.via (boundaryFibre a) (size_iff.mpr kernel))

end Canon.FlagIncidence
