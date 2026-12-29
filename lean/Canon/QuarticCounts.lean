import Canon.QuarticCounts.Diagrams
import Canon.QuarticCounts.Dimension

/-!
# Exact quartic counts

* `count_cons` counts matchings fixed by a permutation of given cycle type.
* `weighted_option` sums traces and fixed matchings over the wreath product.
* `Action.burnside` turns fixed points into orbits.
* `average_expand` rewrites the group average as a product of exponentials.
* `series_exact` proves the elimination of one cycle length at a time.
* `diagram_count` and `curvature_count` apply it to scalar vertices and to the
  curvature symmetry `(2, 2)`, for every number of vertices.
* `contraction_dimension` constructs a basis of the invariant contractions,
  whose size is the group average.

The tables below are evaluated by the kernel.
-/

namespace Canon.QuarticCounts

open CycleSymmetry (Size)

set_option maxRecDepth 100000 in
theorem scalar_table : scalarKind.series 7 = [1, 1, 3, 7, 20, 56, 187, 654] := by decide +kernel

set_option maxRecDepth 100000 in
theorem riemann_table : riemannKind.series 8 = [1, 1, 3, 8, 26, 90, 409, 2246, 16396] := by
  decide +kernel

/-- Seven quartic vertices have 654 vacuum diagrams. -/
theorem diagrams_seven : Size (Diagram 7) 654 :=
  diagram_size (top := 7) (by decide) (by rw [scalar_table]; rfl)

/-- The group average for eight curvature tensors is 16396. -/
theorem curvature_eight : average riemann 8 [] = 16396 :=
  Option.some.inj ((curvature_count (top := 8) (by decide)).symm.trans (by rw [riemann_table]; rfl))

/-- The invariant contractions of eight curvature tensors have a basis of
16396 members. -/
theorem curvature_basis_eight : HasDimension (riemann.Invariant (n := 8)) 16396 := by
  obtain ⟨k, count, basis⟩ := contraction_dimension riemann 8
  have : k = 16396 := by exact_mod_cast count.symm.trans curvature_eight
  exact this ▸ basis

end Canon.QuarticCounts
