import Canon.FlagIncidence.Replay
import Canon.OpenBoundary

/-!
# The boundary quotient in the caller's leg numbering

The quotient identifies two flag symmetries precisely when their relative
move fixes all open slots. Its product is composition of the induced
permutations. The kernel and image have their own generating lists.
-/

namespace Canon.FlagIncidence

open CycleSymmetry (Bij Size)
open Sparse Schreier

variable {k n f : Nat} {D : Diagram k n f} {c d : Coverage.Certificate}

namespace Transport

/-- Leg permutations compose in application order. -/
def legGroup (D : Diagram k n f) :
    Composition.Group (Bij (Fin D.legs.length) (Fin D.legs.length)) where
  one := Bij.refl _
  mul := Bij.trans
  inv := Bij.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul g := Bij.ext g.right
  mul_inv g := Bij.ext g.left

theorem onLeg_trans (a b : Transport D D) :
    (a.trans b).onLeg = a.onLeg.trans b.onLeg := by
  apply Bij.ext
  intro i
  simp only [onLeg, Bij.trans, Bij.symm, D.numbering.left]
  rfl

def legHom (D : Diagram k n f) : Open.Hom (group D) (legGroup D) :=
  ⟨onLeg, onLeg_trans⟩

theorem fixes_iff_one (t : Transport D D) :
    t.FixesBoundary ↔ t.onLeg = (legGroup D).one := by
  rw [fixesBoundary_iff_onLeg]
  exact ⟨fun h => Bij.ext fun r => Fin.ext (h r), fun h r => by rw [h]; rfl⟩

theorem kernel_subgroup (D : Diagram k n f) : Chain.IsSubgroup (group D) FixesBoundary := by
  have eq : (legHom D).Kernel (fun _ => True) = FixesBoundary :=
    funext fun t => (true_and _).trans (propext (fixes_iff_one t).symm)
  rw [← eq]
  exact (legHom D).kernel_subgroup ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩

theorem kernel_normal (a b : Transport D D) (h : b.FixesBoundary) :
    ((a.trans b).trans a.symm).FixesBoundary := by
  apply (fixes_iff_one _).mpr
  change (legHom D).map ((group D).mul ((group D).mul a b) ((group D).inv a)) = _
  have hb : (legHom D).map b = (legGroup D).one := (fixes_iff_one _).mp h
  rw [Open.Hom.map_mul, Open.Hom.map_mul, hb, Composition.Group.mul_one, Open.Hom.map_inv,
    Composition.Group.mul_inv]

theorem same_coset (a b : Transport D D) :
    (a.trans b.symm).FixesBoundary ↔ a.onLeg = b.onLeg :=
  (same_boundary b a).trans onLeg_eq_iff.symm

def cosets (D : Diagram k n f) : Setoid (Transport D D) where
  r a b := a.onLeg = b.onLeg
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def coset (a : Transport D D) : Quotient (cosets D) := Quotient.mk _ a

theorem coset_eq (a b : Transport D D) :
    coset a = coset b ↔ (a.trans b.symm).FixesBoundary :=
  (show coset a = coset b ↔ a.onLeg = b.onLeg from
    ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩).trans (same_coset a b).symm

def cosetMul (a b : Quotient (cosets D)) : Quotient (cosets D) :=
  Quotient.liftOn₂ a b (fun t u => coset (t.trans u)) fun t u t' u' ht hu => by
    apply Quotient.sound
    change (t.trans u).onLeg = (t'.trans u').onLeg
    rw [onLeg_trans, onLeg_trans, show t.onLeg = t'.onLeg from ht, show u.onLeg = u'.onLeg from hu]

abbrev Image (D : Diagram k n f) := {p // ∃ t : Transport D D, t.onLeg = p}

/-- Each class has one realised permutation. The inverse may choose any
lift because its entire class is fixed by that permutation. -/
noncomputable def quotient (D : Diagram k n f) : Bij (Quotient (cosets D)) (Image D) where
  toFun := Quotient.lift (fun t => ⟨t.onLeg, t, rfl⟩) fun _ _ h => Subtype.ext h
  inv p := coset p.property.choose
  left q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      exact (show ∃ t : Transport D D, t.onLeg = a.onLeg from ⟨a, rfl⟩).choose_spec
  right p := Subtype.ext p.property.choose_spec

theorem quotient_mul (a b : Quotient (cosets D)) :
    (quotient D (cosetMul a b)).val = (quotient D a).val.trans (quotient D b).val :=
  Quotient.inductionOn₂ a b onLeg_trans

end Transport

open Transport

/-- In particular, unpin the *pinned* generators. Filtering a generating
list for the free group need not generate the kernel. -/
theorem pinned_generators (v : Coverage.Verified D.pin.graph d) (t : Transport D D) :
    Generated (group D) ((checkedGenerators v).map unpin) t ↔ t.FixesBoundary := by
  constructor
  · intro h
    apply Coset.generated_le (kernel_subgroup D) _ h
    intro g hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
    exact a.unpin_fixes
  · intro h
    have lift (u : Transport D.pin D.pin) (hu : Generated (group D.pin) (checkedGenerators v) u) :
        Generated (group D) ((checkedGenerators v).map unpin) u.unpin := by
      induction hu with
      | one => exact .one
      | gen hm => exact .gen (List.mem_map_of_mem hm)
      | mul _ _ i j => exact .mul i j
      | inv _ i => exact .inv i
    exact lift (t.pin h) (checked_full v _)

theorem image_generators (v : Coverage.Verified D.graph c)
    (p : Bij (Fin D.legs.length) (Fin D.legs.length)) :
    Generated (legGroup D) ((checkedGenerators v).map onLeg) p ↔ ∃ t : Transport D D, t.onLeg = p := by
  constructor
  · intro h
    obtain ⟨t, _, e⟩ := (legHom D).generated_lift h
    exact ⟨t, e⟩
  · rintro ⟨t, rfl⟩
    exact (legHom D).generated_map (checked_full v t)

/-- All three groups and their generators, tied to the same literal piece.
The kernel is normal by `Transport.kernel_normal` and the quotient map is
multiplicative by `Transport.quotient_mul`. -/
theorem piece_result {w : Array Nat} (ok : checkPiece n w c d) :
    ∃ D, readPiece n w = some D ∧
      ∃ (v : Coverage.Verified D.graph c) (u : Coverage.Verified D.pin.graph d),
        (∀ t, Generated (group D) (checkedGenerators v) t) ∧
        (∀ t, Generated (group D) ((checkedGenerators u).map unpin) t ↔ t.FixesBoundary) ∧
        (∀ p, Generated (legGroup D) ((checkedGenerators v).map onLeg) p ↔
          ∃ t : Transport D D, t.onLeg = p) ∧
        Size (Transport D D) c.order ∧ Size {t : Transport D D // t.FixesBoundary} d.order ∧
        Size (Image D) (c.order / d.order) ∧
        Size (Quotient (cosets D)) (c.order / d.order) ∧
        0 < d.order ∧ c.order / d.order * d.order = c.order := by
  obtain ⟨D, read, v, u, total, kernel, _⟩ := piece_exact ok
  obtain ⟨E, eq, _, _, image, pos, mul⟩ := piece_orders ok
  cases Option.some.inj (read.symm.trans eq)
  exact ⟨D, read, v, u, checked_full v, pinned_generators u, image_generators v, total, kernel,
    image, CycleSymmetry.Size.via (quotient D) image, pos, mul⟩

end Canon.FlagIncidence
