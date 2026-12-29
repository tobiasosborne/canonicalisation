import Canon.Quartic.Compact
import Canon.Quartic.Labels

/-!
# Compact elements as combinations of contractions

An element stands for the trace of a multiple of one frequency vector. Written
out it is a rational combination of the contractions with all choices of
splits. On a signed function it reads off one scaled frequency coefficient.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck
open Eis (ofRat omega)

variable {n : Nat}

/-- The multiplier as an element of the field. -/
def Element.scalar (d : Element) : Eis := ⟨d.a, d.b⟩

/-- The rational coefficient of the contraction with the splits `x`. -/
def Element.weight (n : Nat) (d : Element) (x : Fin n → Fin 3) : Rat :=
  trace (d.scalar * rot omega (-phase n d.root x)) * (3 ^ n * if d.half then 2 else 1 : Rat)⁻¹

/-- The value of an element, given the values of the single contractions. -/
def Element.value (n : Nat) (d : Element) (f : (Fin n → Fin 3) → Rat) : Rat :=
  lsum (choices n) fun x => d.weight n x * f x

theorem value_linear (d : Element) : Linear (d.value n) :=
  linear_sum (choices n) (d.weight n) fun x => x

/-- An element reads off the trace of one scaled coefficient. -/
theorem value_spectrum (d : Element) (f : (Fin n → Fin 3) → Rat) :
    d.value n f = trace (d.scalar * spectrum n f d.root) *
      (3 ^ n * if d.half then 2 else 1 : Rat)⁻¹ := by
  rw [Element.value, spectrum, analyse]
  simp only [Element.weight]
  induction choices n with
  | nil =>
    rw [lsum_nil, lsum_nil, show d.scalar * 0 = 0 by grind, trace_zero]
    grind
  | cons x l ih =>
    have split (s u z : Eis) (q : Rat) :
        trace (s * (u * ofRat q + z)) = trace (s * u) * q + trace (s * z) := by
      simp [trace, ofRat]
      grind
    rw [lsum_cons, lsum_cons, ih, split]
    grind

theorem value_zero {d : Element} {f : (Fin n → Fin 3) → Rat} (h : d.value n f = 0) :
    trace (d.scalar * spectrum n f d.root) = 0 := by
  rw [value_spectrum] at h
  have pow (n : Nat) : (3 : Rat) ^ n ≠ 0 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      intro z
      have : (3 : Rat) ^ n * 3 = 0 := by grind
      rcases Field.of_mul_eq_zero this with h | h
      · exact ih h
      · exact absurd h (by decide +kernel)
  have ne : (3 ^ n * if d.half then 2 else 1 : Rat) ≠ 0 := by
    intro z
    rcases Field.of_mul_eq_zero z with h | h
    · exact pow n h
    · split at h <;> exact absurd h (by decide +kernel)
  have := Field.mul_inv_cancel ne
  rcases Field.of_mul_eq_zero h with h | h
  · exact h
  · rw [h] at this
    exact absurd this (by grind)

/-- On an orbit that conjugation maps to itself the coefficient lies on a
rational line, and the chosen multiplier does not annihilate it. -/
theorem multiplier_free (odd : Bool) (k : Nat) (hk : k < 3) {z : Eis}
    (h : conj z = flip odd (z * pow3 omega k))
    (h' : trace (⟨(multiplier odd k).1, (multiplier odd k).2⟩ * z) = 0) : z = 0 := by
  have h1 := congrArg Eis.re h
  have h2 := congrArg Eis.im h
  match k, hk with
  | 0, _ | 1, _ | 2, _ =>
    cases odd <;>
      simp [multiplier, trace, conj, flip, pow3, rot, omega, Fin.ofNat] at h1 h2 h' <;>
      apply Eis.ext <;> simp <;> grind

/-- The two elements at a conjugate pair separate the coefficient. -/
theorem pair_free {r : Nat} {z : Eis} (h : trace ((⟨r, 1, 0, false⟩ : Element).scalar * z) = 0)
    (h' : trace ((⟨r, 0, 1, false⟩ : Element).scalar * z) = 0) : z = 0 := by
  simp [trace, Element.scalar] at h h'
  apply Eis.ext <;> simp <;> grind

/-! ## Membership in the computed list -/

variable {N : Nat}

/-- The elements at a root, in terms of the label of the complementary word. -/
theorem block_eq (odd : Bool) (L : Labels N) (r e : Fin N) (h : e.val = N - 1 - r.val) :
    block odd L r = if L.lab e / 3 < r.val then [] else if L.lab e / 3 = r.val then
      [⟨r.val, (multiplier odd (L.lab e % 3)).1, (multiplier odd (L.lab e % 3)).2, true⟩]
    else [⟨r.val, 1, 0, false⟩, ⟨r.val, 0, 1, false⟩] := by
  rw [show e = ⟨N - 1 - r.val, by omega⟩ from Fin.ext h]
  rfl

theorem mem_collect {odd : Bool} {L : Labels N} {d : Element} (k : Nat) :
    ∀ (h : k ≤ N) (out : List Element), d ∈ collect odd L k h out ↔
      d ∈ out ∨ ∃ r : Fin N, r.val < k ∧ alive L r = true ∧ d ∈ block odd L r := by
  induction k with
  | zero => intro h out; simp [collect]
  | succ k ih =>
    intro h out
    rw [collect, ih]
    have last (r : Fin N) : r.val < k + 1 ↔ r.val < k ∨ r = ⟨k, h⟩ := by
      rw [Fin.ext_iff]
      exact ⟨fun h => by simp only; omega, fun h => by simp only at h; omega⟩
    simp only [last, or_and_right, _root_.exists_or, exists_eq_left]
    split
    · rename_i live
      simp only [live, List.mem_append, true_and]
      grind
    · rename_i dead
      simp only [dead, false_and, or_false, Bool.false_eq_true]

theorem mem_elements {odd : Bool} {L : Labels N} {d : Element} :
    d ∈ elements odd L ↔ ∃ r : Fin N, alive L r = true ∧ d ∈ block odd L r := by
  rw [elements, mem_collect]
  simp

end Canon.Quartic.Compact
