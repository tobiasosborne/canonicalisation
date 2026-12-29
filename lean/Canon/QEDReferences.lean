import Canon.QEDCounts

/-!
# Cardinalities for labelled scattering processes

These witnesses are checked in the kernel with the component recurrence
on actual contractions. Index zero in the flavour parameter gives one
species. Each entry counts vertex orbits with the boundary fixed.
-/
namespace Canon.QEDReferences

open QEDCounts

def bhabha : List (List (List Nat)) :=
  [[[]],
   [[1, 0, 2, 0, 10, 0, 74, 0, 706, 0, 8162, 0, 110410, 0, 1708394]],
   [[0, 0, 2, 0, 26, 0, 330, 0, 4546, 0, 69154, 0, 1162266, 0, 21499754]]]

set_option maxRecDepth 100000 in
private theorem bhabha_checked : Solves .all 1 (labelled bhabha) 14 2 0 := by
  decide +kernel

theorem bhabha_five :
    QuarticCounts.card (QEDCounts.Diagram .all 0 12 2 2 0) = 1162266 := by
  exact diagrams_exact (k := 0) bhabha_checked (by decide) (by decide) (by decide) (by decide)

theorem bhabha_six :
    QuarticCounts.card (QEDCounts.Diagram .all 0 14 2 2 0) = 21499754 := by
  exact diagrams_exact (k := 0) bhabha_checked (by decide) (by decide) (by decide) (by decide)

def bhabhaEven : List (List (List Nat)) :=
  [[[]],
   [[1, 0, 1, 0, 4, 0, 25, 0, 208, 0, 2146, 0, 26368]],
   [[0, 0, 2, 0, 18, 0, 178, 0, 2036, 0, 26772, 0, 399922]]]

set_option maxRecDepth 100000 in
private theorem bhabhaEven_checked : Solves .furry 1 (labelled bhabhaEven) 12 2 0 := by
  decide +kernel

theorem bhabha_furry :
    QuarticCounts.card (QEDCounts.Diagram .furry 0 12 2 2 0) = 399922 := by
  exact diagrams_exact (k := 0) bhabhaEven_checked (by decide) (by decide) (by decide) (by decide)

def annihilation : List (List (List Nat)) :=
  [[[],
    [0, 1, 0, 2, 0, 10, 0, 74, 0, 706, 0],
    [0, 0, 1, 0, 6, 0, 50, 0, 518, 0, 6354]],
   [[1, 0, 2, 0, 10, 0, 74, 0, 706, 0, 8162],
    [0, 1, 0, 6, 0, 50, 0, 518, 0, 6354, 0],
    [0, 0, 2, 0, 24, 0, 300, 0, 4144, 0, 63540]]]

set_option maxRecDepth 100000 in
private theorem annihilation_checked : Solves .all 1 (labelled annihilation) 10 1 2 := by
  decide +kernel

theorem annihilation_connected :
    QuarticCounts.card (QEDCounts.Diagram .all 0 10 1 1 2) = 63540 := by
  exact diagrams_exact (k := 0) annihilation_checked (by decide) (by decide) (by decide) (by decide)

end Canon.QEDReferences
