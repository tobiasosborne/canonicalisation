import Canon.PairCheck

/-!
Check all observable fields of a paired wiring certificate. The specification
quantifies over the actual sets of stabilisers, images and signs. The checker
uses the signature formulas, never an enumeration of these sets.
-/

namespace Canon.PairCheck
open Wiring
open CycleSymmetry (Size)

variable {n : Nat}

/-- Semantic meaning of a decoded claim. The left move is a pullback. -/
structure Exact (w : Raw n) (p q : Boundary n) (c : Claim) : Prop where
  parts : c.parts = signature w
  chosen : c.image = representative c.parts
  reaches : c.image = table (act w p.symm q)
  signs : ∀ s, c.sign.allows s = true ↔ Reaches w (act w p.symm q) s
  stabiliser : Size (Stabiliser w) c.stabiliser
  orbit : Size (Orbit w) c.orbit

/-- The input and the two boundary tables themselves must also be valid. -/
def Valid (n : Nat) (xs : List Nat) (c : Claim) : Prop :=
  ∃ (w : Raw n) (p q : Boundary n), xs = table w ∧
    c.positions = table p.toBij ∧ c.labels = table q.toBij ∧ Exact w p q c

def checkFields (w : Raw n) (p q : Boundary n) (c : Claim) : Bool :=
  let parts := signature w
  decide (c.parts = parts ∧ c.image = representative parts ∧
    c.image = table (act w p.symm q) ∧ c.sign = report parts (negative p.toBij) ∧
    c.stabiliser = Partitions.stabilizerOrder parts ∧ c.orbit = Partitions.orbitCount parts)

theorem fields_iff (w : Raw n) (p q : Boundary n) (c : Claim) :
    checkFields w p q c = true ↔ Exact w p q c := by
  rw [checkFields, decide_eq_true_eq]
  constructor
  · rintro ⟨parts, chosen, reaches, signs, stab, orbit⟩
    refine ⟨parts, parts.symm ▸ chosen, reaches, ?_, ?_, ?_⟩
    · intro s
      rw [signs, reaches_iff]
    · rw [stab]
      exact Paired.stabiliser_order w
    · rw [orbit]
      exact orbit_size w
  · intro h
    refine ⟨h.parts, h.parts ▸ h.chosen, h.reaches, sign_ext (fun s => ?_),
      size_unique h.stabiliser (Paired.stabiliser_order w), size_unique h.orbit (orbit_size w)⟩
    exact (h.signs s).trans (reaches_iff w p q s)

def verify (n : Nat) (xs : List Nat) (c : Claim) : Bool :=
  ((readRaw n xs).bind fun w =>
    (readBoundary n c.positions).bind fun p =>
    (readBoundary n c.labels).bind fun q =>
    some (checkFields w p q c)) == some true

theorem verify_iff (n : Nat) (xs : List Nat) (c : Claim) :
    verify n xs c = true ↔ Valid n xs c := by
  simp only [verify, beq_iff_eq, Option.bind_eq_some_iff, readRaw_iff,
    readBoundary_iff, Option.some.injEq, fields_iff]
  constructor
  · rintro ⟨w, hw, p, hp, q, hq, good⟩
    exact ⟨w, p, q, hw, hp, hq, good⟩
  · rintro ⟨w, p, q, hw, hp, hq, good⟩
    exact ⟨w, hw, p, hp, q, hq, good⟩

/-- Two accepted images coincide exactly when their sources are equivalent. -/
theorem images_iff {x y : Raw n} {a b : Claim}
    (hx : verify n (table x) a = true) (hy : verify n (table y) b = true) :
    a.image = b.image ↔ Equivalent x y := by
  obtain ⟨w, p, q, ew, _, _, ex⟩ := (verify_iff ..).mp hx
  obtain ⟨v, u, t, ev, _, _, ey⟩ := (verify_iff ..).mp hy
  cases table_injective ew
  cases table_injective ev
  rw [← signature_eq_iff]
  constructor
  · intro h
    have e := table_injective (ex.reaches.symm.trans (h.trans ey.reaches))
    have f := (signature_eq_iff ..).mpr (show Equivalent x (act x p.symm q) from ⟨_, _, rfl⟩)
    have g := (signature_eq_iff ..).mpr (show Equivalent y (act y u.symm t) from ⟨_, _, rfl⟩)
    exact f.trans ((congrArg signature e).trans g.symm)
  · intro h
    rw [ex.chosen, ey.chosen, ex.parts, ey.parts, h]

end Canon.PairCheck
