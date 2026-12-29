import Canon.Quartic.OrdinarySmall

/-!
# Quadratic curvature invariants as single contractions

The checker accepts one contraction for each of the three diagrams of degree
two inside the kernel.
-/

namespace Canon.Quartic.Ordinary

open Canon.QuarticCheck Canon.Quartic.Compact

/-- `R_abab R_cdcd`, `R_abac R_dbdc` and `R_abcd R_acbd`, up to signs and names. -/
def squares : List Claim :=
  [⟨⟨2, [2, 0, 2], 128, 1⟩, [3]⟩, ⟨⟨2, [1, 2, 1], 16, 1⟩, [3]⟩, ⟨⟨2, [0, 4, 0], 48, 1⟩, [1]⟩]

/-- The three contractions are a basis for two curvature tensors. -/
theorem basis_two : ∃ M, Complete (n := 2) squares M := checkSmall_sound (by decide +kernel)

/-- The full square `R_abcd R_abcd` is twice another contraction of the same
diagram. It spans the same line, but the checker wants odd values. -/
theorem even_word : checkRow 2 ⟨2, [0, 4, 0], 48, 1⟩ [0] = none := by decide +kernel

end Canon.Quartic.Ordinary
