import Canon.Quartic.CompactSmall

/-!
# Quadratic curvature invariants evaluated by the kernel

The checker accepts the three diagrams of degree two inside the kernel.
-/

namespace Canon.Quartic.Compact

open Canon.QuarticCheck

/-- The squares of the scalar, Ricci and Riemann tensors. -/
def squares : List Claim :=
  [⟨⟨2, [2, 0, 2], 128, 1⟩, [⟨0, 1, 0, true⟩]⟩,
   ⟨⟨2, [1, 2, 1], 16, 1⟩, [⟨0, 1, 0, true⟩]⟩,
   ⟨⟨2, [0, 4, 0], 48, 1⟩, [⟨1, 1, 0, true⟩]⟩]

/-- The three squares are a basis of the contractions of two curvature tensors. -/
theorem basis_two : ∃ M, Complete (n := 2) squares M := checkSmall_sound (by decide +kernel)

theorem quadratic : HasDim (Curved (F := Rat) (n := 2)) 3 := by
  obtain ⟨_, h⟩ := basis_two
  exact h.dimension

end Canon.Quartic.Compact
