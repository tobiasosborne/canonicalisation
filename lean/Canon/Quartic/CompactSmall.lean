import Canon.Quartic.Complete
import Canon.QuarticCheck.Small

/-!
# Compact bases evaluated by the kernel

At degrees one and two the kernel runs the checker itself. These theorems do
not depend on compiled code. The rejected claims change one field of a correct
claim.
-/

namespace Canon.Quartic.Compact

open Canon.QuarticCheck
open Matching

/-- The checker with a quadratic distinctness test, which the kernel can evaluate. -/
def checkSmall (n : Nat) (cs : List Claim) : Bool :=
  match checkRows n cs with
  | none => false
  | some es => mass n es == oddProduct (2 * n) && decide (es.map (·.print)).Nodup

theorem checkSmall_sound {n : Nat} {cs : List Claim} (h : checkSmall n cs = true) :
    ∃ M, Complete (n := n) cs M := by
  rw [checkSmall] at h
  cases e : checkRows n cs with
  | none => rw [e] at h; cases h
  | some es =>
    rw [e] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact complete_of_entries e h.1 h.2

/-- The double loop. The multiplier is `1 + 2 ω`. -/
def scalar : Claim := ⟨⟨1, [2], 8, 1⟩, [⟨0, 1, 2, true⟩]⟩

/-- The squares of the scalar, Ricci and Riemann tensors. -/
def squares : List Claim :=
  [⟨⟨2, [2, 0, 2], 128, 1⟩, [⟨0, 1, 0, true⟩]⟩,
   ⟨⟨2, [1, 2, 1], 16, 1⟩, [⟨0, 1, 0, true⟩]⟩,
   ⟨⟨2, [0, 4, 0], 48, 1⟩, [⟨1, 1, 0, true⟩]⟩]

/-- The scalar curvature spans the contractions of one curvature tensor. -/
theorem basis_one : ∃ M, Complete (n := 1) [scalar] M := checkSmall_sound (by decide +kernel)

/-- The three squares are a basis of the contractions of two curvature tensors. -/
theorem basis_two : ∃ M, Complete (n := 2) squares M := checkSmall_sound (by decide +kernel)

theorem quadratic : HasDim (Curved (F := Rat) (n := 2)) 3 := by
  obtain ⟨_, h⟩ := basis_two
  exact h.dimension

/-! ## Rejected claims -/

theorem wrong_root : checkRow 1 { scalar with basis := [⟨1, 1, 2, true⟩] } = none := by
  decide +kernel
theorem wrong_multiplier : checkRow 1 { scalar with basis := [⟨0, 1, 1, true⟩] } = none := by
  decide +kernel
theorem wrong_half : checkRow 1 { scalar with basis := [⟨0, 1, 2, false⟩] } = none := by
  decide +kernel
theorem missing_element : checkRow 1 { scalar with basis := [] } = none := by decide +kernel
theorem repeated_element :
    checkRow 1 { scalar with basis := [⟨0, 1, 2, true⟩, ⟨0, 1, 2, true⟩] } = none := by
  decide +kernel
theorem wrong_dimension :
    checkRow 1 ⟨⟨1, [2], 8, 2⟩, [⟨0, 1, 2, true⟩, ⟨0, 1, 2, true⟩]⟩ = none := by decide +kernel
theorem wrong_order : checkRow 1 ⟨⟨1, [2], 4, 1⟩, [⟨0, 1, 2, true⟩]⟩ = none := by decide +kernel

/-- The only diagram of degree one is missing, or listed twice. -/
theorem missing_diagram : checkSmall 1 [] = false := by decide +kernel
theorem repeated_diagram : checkSmall 1 [scalar, scalar] = false := by decide +kernel

end Canon.Quartic.Compact
