import Canon.FlagIncidence.Exact
import Canon.FlagIncidence.Words

/-!
# Checked quartic words, cuts and open pieces

These adapters supply the graph to the sparse coverage checker. The graph
need not be parsed from an untrusted certificate. The recovered generators
and group orders refer to the caller's original slot indices.
-/

namespace Canon.FlagIncidence

open QuarticCheck QuarticCheck.Matching
open Sparse Sparse.Coverage
open CycleSymmetry (Bij)

variable {n left right : Nat} {M N : Matching n} {g h : Move n}
  {c d : Coverage.Certificate} {w : Array Nat}

/-- The actual quartic slot automorphisms preserving the ordered cut. -/
def Preserves (M : Matching n) (left : Nat) (g : Move n) : Prop :=
  Maps g M M ∧ (∀ s, s.val < 4 * left ↔ (g s).val < 4 * left)

theorem Displays.unique {p : Nat → Nat} (a : Displays g p) (b : Displays h p) : g = h :=
  Move.ext fun i => Fin.ext (Nat.add_left_cancel ((a.2 i).symm.trans (b.2 i)))

theorem quartic_full (v : Coverage.Verified (quartic M left).graph c) (g : Move n) :
    Preserves M left g ↔ ∃ p, Count.Generated c.generators p ∧ Displays g p := by
  constructor
  · rintro ⟨maps, sides⟩
    let t := ofMove maps (cut_slots_iff.mpr sides)
    obtain ⟨p, hp, eq⟩ := (v.full _).mp t.iso
    exact ⟨p, hp, fun i => (eq _ (Diagram.vertex_lt _ i)).symm.trans (t.push_vertex i),
      fun i => (eq _ (Diagram.flag_lt _ i)).symm.trans (t.push_flag i)⟩
  · rintro ⟨p, hp, shows⟩
    obtain ⟨h, maps, sides, also⟩ := quartic_iso_iff.mp (v.legal.generated hp)
    exact (also.unique shows) ▸ (show Preserves M left h from ⟨maps, sides⟩)

theorem quartic_order (v : Coverage.Verified (quartic M left).graph c) :
    CycleSymmetry.Size {g // Preserves M left g} c.order := by
  have eq : Preserves M left =
      fun g => Maps g M M ∧ carry g (cut left) = cut left := by
    funext g
    exact propext (and_congr_right' cut_slots_iff.symm)
  rw [eq]
  exact CycleSymmetry.Size.via (moveBij ..) (checked_order v)

theorem unmarked_order (v : Coverage.Verified (quartic M).graph c) :
    CycleSymmetry.Size (Aut M) c.order :=
  CycleSymmetry.Size.via (autBij M) (checked_order v)

/-- Compare two checked results without identifying their graph convention
with the ordering chosen by a quartic canonicaliser. -/
theorem quartic_canonical (v : Coverage.Verified (quartic M left).graph c)
    (u : Coverage.Verified (quartic N right).graph d) :
    (∃ g, Maps g M N ∧ carry g (cut left) = cut right) ↔
      c.representative = d.representative := by
  rw [← checked_canonical v u]
  exact ⟨fun ⟨_, maps, col⟩ => ⟨ofMove maps col⟩,
    fun ⟨t⟩ => ⟨toMove t, toMove_maps _, toMove_carry _⟩⟩

/-- Each cut placement has one lift for each marked automorphism. -/
def placementFibre (a : Aut M) (side : Fin n → Fin 2) :
    Bij {b : Aut M // carry b.val side = carry a.val side}
      (Transport (coloured M side) (coloured M side)) :=
  let t := ofMove a.property (rfl : carry a.val side = _)
  let forget : Bij {b : Aut M // carry b.val side = carry a.val side}
      {g : Move n // Maps g M M ∧ carry g side = carry a.val side} :=
    ⟨fun b => ⟨b.val.val, b.val.property, b.property⟩,
      fun g => ⟨⟨g.val, g.property.1⟩, g.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  (forget.trans (moveBij ..)).trans t.routes.symm

/-- Counts of cuts use the full group of the very same matching. -/
theorem cut_order (v : Coverage.Verified (quartic M).graph c)
    (u : Coverage.Verified (quartic M left).graph d) :
    ∃ r, CycleSymmetry.Size {side // ∃ a : Aut M, carry a.val (cut left) = side} r ∧
      r * d.order = c.order :=
  QuarticCheck.Size.image (fun a : Aut M => carry a.val (cut left)) (unmarked_order v)
    (fun a => CycleSymmetry.Size.via (placementFibre a _) (checked_order u))

/-- Read a literal mate word, reject an invalid cut, then replay sparse coverage.
Use `left = n` for the unmarked group. -/
def checkQuartic (n left : Nat) (w : Array Nat) (c : Coverage.Certificate) : Bool :=
  decide (left ≤ n) && (readMatching n w).any fun M => Coverage.check (quartic M left).graph c

theorem checkQuartic_iff :
    checkQuartic n left w c ↔ left ≤ n ∧
      ∃ M : Matching n, mateWord M = w ∧ Coverage.check (quartic M left).graph c := by
  simp only [checkQuartic, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true,
    readMatching_iff]

/-- End to end from the caller's array to the precise slot group. -/
theorem quartic_exact (ok : checkQuartic n left w c) :
    left ≤ n ∧ ∃ M : Matching n, mateWord M = w ∧ Coverage.Verified (quartic M left).graph c ∧
      CycleSymmetry.Size {g // Preserves M left g} c.order ∧
      ∀ g, Preserves M left g ↔ ∃ p, Count.Generated c.generators p ∧ Displays g p := by
  obtain ⟨le, M, eq, checked⟩ := checkQuartic_iff.mp ok
  have v := Coverage.sound checked
  exact ⟨le, M, eq, v, quartic_order v, quartic_full v⟩

/-- Pinned representatives agree exactly when a transport carries leg
number `r` to leg number `r`, even when the open slots have moved. -/
theorem pinned_canonical {k m f l : Nat} {D : Diagram k n f} {E : Diagram k m l}
    (v : Coverage.Verified D.pin.graph c) (u : Coverage.Verified E.pin.graph d) :
    (∃ t : Transport D E, ∀ r, (t.onLeg r).val = r.val) ↔
      c.representative = d.representative := by
  rw [← checked_canonical v u]
  exact ⟨fun ⟨t, h⟩ => ⟨t.pin (t.fixesBoundary_iff_onLeg.mpr h)⟩,
    fun ⟨t⟩ => ⟨t.unpin, t.unpin.fixesBoundary_iff_onLeg.mp t.unpin_fixes⟩⟩

/-- Count the induced permutations in free-leg numbering. -/
theorem numbered_boundary_order {k f : Nat} {D : Diagram k n f}
    (v : Coverage.Verified D.graph c) (u : Coverage.Verified D.pin.graph d) :
    ∃ r, CycleSymmetry.Size {p // ∃ t : Transport D D, t.onLeg = p} r ∧
      r * d.order = c.order := by
  apply QuarticCheck.Size.image Transport.onLeg (checked_order v)
  intro a
  simp only [Transport.onLeg_eq_iff]
  exact CycleSymmetry.Size.via (boundaryFibre a) (checked_order u)

/-- Use one and the same parsed piece for the free and pinned checks. -/
def checkPiece (n : Nat) (w : Array Nat) (c d : Coverage.Certificate) : Bool :=
  (readPiece n w).any fun D => Coverage.check D.graph c && Coverage.check D.pin.graph d

theorem checkPiece_iff :
    checkPiece n w c d ↔ ∃ D, readPiece n w = some D ∧
      Coverage.check D.graph c ∧ Coverage.check D.pin.graph d := by
  simp only [checkPiece, Option.any_eq_true, Bool.and_eq_true]

/-- The two sparse orders are the orders of the piece and its pointwise
boundary kernel. Their quotient counts distinct boundary permutations. -/
theorem piece_exact (ok : checkPiece n w c d) :
    ∃ D, readPiece n w = some D ∧ Coverage.Verified D.graph c ∧ Coverage.Verified D.pin.graph d ∧
      CycleSymmetry.Size (Transport D D) c.order ∧
      CycleSymmetry.Size {t : Transport D D // t.FixesBoundary} d.order ∧
      ∃ r, CycleSymmetry.Size {p // ∃ t : Transport D D, t.boundary = p} r ∧
        r * d.order = c.order := by
  obtain ⟨D, read, free, pinned⟩ := checkPiece_iff.mp ok
  have v := Coverage.sound free
  have u := Coverage.sound pinned
  exact ⟨D, read, v, u, checked_order v,
    CycleSymmetry.Size.via (pinBij D D).symm (checked_order u),
    boundary_order (size_iff.mp (checked_order v)) (size_iff.mp (checked_order u))⟩

/-- The three numbers printed on successful piece replay. The division is
exact and the boundary acts on zero-based ranks in the ordered free list. -/
theorem piece_orders (ok : checkPiece n w c d) :
    ∃ D, readPiece n w = some D ∧
      CycleSymmetry.Size (Transport D D) c.order ∧
      CycleSymmetry.Size {t : Transport D D // t.FixesBoundary} d.order ∧
      CycleSymmetry.Size {p // ∃ t : Transport D D, t.onLeg = p} (c.order / d.order) ∧
      0 < d.order ∧ c.order / d.order * d.order = c.order := by
  obtain ⟨D, read, v, u, total, kernel, _⟩ := piece_exact ok
  obtain ⟨r, image, eq⟩ := numbered_boundary_order v u
  have div : c.order / d.order = r := by rw [← eq, Nat.mul_div_cancel _ u.positive]
  exact ⟨D, read, total, kernel, div.symm ▸ image, u.positive, by rw [div, eq]⟩

end Canon.FlagIncidence
