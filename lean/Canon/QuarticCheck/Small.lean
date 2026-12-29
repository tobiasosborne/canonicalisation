import Canon.QuarticCheck.Atlas

/-!
# Atlases evaluated by the kernel

At degrees one and two the kernel can run the row checker itself. These
theorems do not depend on compiled code. The rejected rows change one number
of a correct row.
-/

namespace Canon.QuarticCheck

/-- The checker with a quadratic distinctness test, which the kernel can evaluate. -/
def checkSmall (n : Nat) (rows : List Row) : Bool :=
  match checkRows n rows with
  | none => false
  | some es => mass n es == oddProduct (2 * n) && decide (es.map (·.print)).Nodup

theorem checkSmall_sound {n : Nat} {rows : List Row} (h : checkSmall n rows = true) :
    ∃ M, Atlas n rows M := by
  rw [checkSmall] at h
  cases e : checkRows n rows with
  | none => rw [e] at h; cases h
  | some es =>
    rw [e] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact entries_sound e h.1 h.2

/-- The double loop has eight symmetries and gives the scalar curvature. -/
theorem atlas_one : ∃ M, Atlas 1 [⟨1, [2], 8, 1⟩] M := checkSmall_sound (by decide +kernel)

/-- Two double loops, two loops joined by two edges, and four parallel edges.
These are the squares of the scalar, Ricci and Riemann tensors. -/
theorem atlas_two : ∃ M,
    Atlas 2 [⟨2, [2, 0, 2], 128, 1⟩, ⟨2, [1, 2, 1], 16, 1⟩, ⟨2, [0, 4, 0], 48, 1⟩] M :=
  checkSmall_sound (by decide +kernel)

/-- There are three independent quadratic curvature invariants. -/
theorem quadratic : HasDim (Invariant (F := Rat) 2) 3 := by
  obtain ⟨_, h⟩ := atlas_two
  exact h.dimension

theorem wrong_order : checkRow 1 ⟨1, [2], 4, 1⟩ = none := by decide +kernel
theorem wrong_dimension : checkRow 1 ⟨1, [2], 8, 2⟩ = none := by decide +kernel
theorem wrong_edges : checkRow 1 ⟨1, [1], 8, 1⟩ = none := by decide +kernel
theorem wrong_degree : checkRow 1 ⟨2, [2], 8, 1⟩ = none := by decide +kernel

end Canon.QuarticCheck
