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

/-- Give each free flag a colour encoding both its index and original colour.
Matched flags keep their colours. Their mates distinguish them from free ones. -/
def Diagram.pin (D : Diagram k n f) : Diagram k n f :=
  { D with flagColour := fun i =>
      if D.mate i = none then 1 + (i.val + f * D.flagColour i) else D.flagColour i }

private theorem flag_count (b : Bij (Fin f) (Fin g)) : f = g :=
  QuarticCheck.Size.unique (CycleSymmetry.Size.fin f)
    (CycleSymmetry.Size.via b (CycleSymmetry.Size.fin g))

private theorem unpack {i : Fin f} {j : Fin g} {a b : Nat} (same : f = g)
    (h : 1 + (i.val + f * a) = 1 + (j.val + g * b)) : i.val = j.val ∧ a = b := by
  subst g
  have eq := Nat.add_left_cancel h
  have lo := congrArg (· % f) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at lo
  rw [lo] at eq
  exact ⟨lo, Nat.mul_left_cancel (by omega) (Nat.add_left_cancel eq)⟩

namespace Transport

/-- Pin every open index pointwise, independently of repeated colours. -/
def FixesBoundary (t : Transport D E) : Prop :=
  ∀ i, D.mate i = none → (t.flag i).val = i.val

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
    D.flagColour i = E.flagColour (u.flag i) ∧ (D.mate i = none → (u.flag i).val = i.val) := by
  have h := u.flags i
  have openEq : E.mate (u.flag i) = none ↔ D.mate i = none := u.open_iff i
  simp only [Diagram.pin, openEq] at h
  by_cases e : D.mate i = none
  · rw [ite_eq_left e, ite_eq_left e] at h
    obtain ⟨idx, col⟩ := unpack (i := i) (j := u.flag i) (flag_count u.flag) h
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

theorem pin_iso_iff {p : Nat → Nat} :
    Iso D.pin.graph E.pin.graph p ↔ Iso D.graph E.graph p ∧
      ∀ i, D.mate i = none → p (n + i.val) = m + i.val := by
  rw [iso_iff, iso_iff]
  constructor
  · rintro ⟨u, h⟩
    refine ⟨⟨u.unpin, h⟩, fun i e => ?_⟩
    rw [← h _ (by omega), u.push_flag]
    exact congrArg (m + ·) (u.unpin_fixes i e)
  · rintro ⟨⟨t, h⟩, fixed⟩
    have fix : t.FixesBoundary := by
      intro i e
      apply Nat.add_left_cancel (n := m)
      rw [← t.push_flag, h _ (by omega), fixed i e]
    exact ⟨t.pin fix, h⟩

private theorem same_boundary (a t : Transport D D) :
    (t.trans a.symm).FixesBoundary ↔ t.boundary = a.boundary := by
  constructor
  · intro h
    apply Bij.ext
    intro i
    apply Subtype.ext
    change t.flag i.val = a.flag i.val
    have e : a.flag.inv (t.flag i.val) = i.val := Fin.ext (h _ i.property)
    exact (a.flag.right _).symm.trans (congrArg a.flag.toFun e)
  · intro h i hi
    have e : t.flag i = a.flag i :=
      congrArg Subtype.val (congrArg (fun b => b.toFun ⟨i, hi⟩) h)
    change (a.flag.inv (t.flag i)).val = i.val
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
