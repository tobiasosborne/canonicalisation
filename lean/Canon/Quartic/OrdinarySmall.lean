import Canon.Quartic.OrdinaryAtlas
import Canon.QuarticCheck.Small

/-!
# Bases of single contractions evaluated by the kernel

At degrees one and two the kernel runs the checker itself. These theorems do
not depend on compiled code. The rejected claims change one field of a
correct claim.
-/

namespace Canon.Quartic.Ordinary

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

/-- The double loop. The word `1` reads `R_aabb` as `R_abba`. -/
def scalar : Claim := ⟨⟨1, [2], 8, 1⟩, [1]⟩

/-- The scalar curvature spans the contractions of one curvature tensor. -/
theorem basis_one : ∃ M, Complete (n := 1) [scalar] M := checkSmall_sound (by decide +kernel)

/-! ## Rejected claims -/

/-- `R_aabb` vanishes. -/
theorem zero_word : checkRow 1 scalar.graph [0] = none := by decide +kernel
theorem long_word : checkRow 1 scalar.graph [2] = none := by decide +kernel
theorem missing_word : checkRow 1 scalar.graph [] = none := by decide +kernel
theorem repeated_word : checkRow 1 ⟨1, [2], 8, 2⟩ [1, 1] = none := by decide +kernel
theorem wrong_dimension : checkRow 1 ⟨1, [2], 8, 2⟩ [0, 1] = none := by decide +kernel
theorem wrong_order : checkRow 1 ⟨1, [2], 4, 1⟩ [1] = none := by decide +kernel

/-- The only diagram of degree one is missing, or listed twice. -/
theorem missing_diagram : checkSmall 1 [] = false := by decide +kernel
theorem repeated_diagram : checkSmall 1 [scalar, scalar] = false := by decide +kernel

end Canon.Quartic.Ordinary
