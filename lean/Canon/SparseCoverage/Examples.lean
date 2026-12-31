import Canon.SparseCoverage.Exact

/-!
A tiny complete certificate and kernel reductions of the sibling replay
on the three-vertex path. The file test runs the entire path certificate.
-/

namespace Canon.Sparse.Coverage.Examples

def empty : Graph := ⟨#[], #[]⟩

def trivialProof : Certificate := ⟨#[], empty, [], [], 1, [.leaf]⟩

theorem empty_ok : check empty trivialProof = true := by
  simp [check, closed, empty, trivialProof, checkIso, checkPerm, Graph.n, replay,
    start, refine, Position.target, finish, key, code, Goal.key, Certificate.goal,
    positions, table, tied]

theorem empty_order : Size 1 (Automorphism empty) := (sound empty_ok).order

private def fork : Goal :=
  ⟨[1, 2, 0], [1, 0, 1, 0], ⟨#[0, 0, 0], #[[2], [2], [0, 1]]⟩, [#[0, 2, 1]]⟩

private def root : Position := ⟨[], [0, 1, 2], ⟨#[2, 0, 0], [1, 0]⟩⟩

private def first : Visit
  | 1, [.leaf] => some (1, [])
  | _, _ => none

theorem sibling : scan fork root first [⟨1, none⟩, ⟨2, some (1, 0)⟩] [] [.leaf] =
    some ([(2, 1), (1, 1)], []) := by decide +kernel

theorem forward_reference : scan fork root first [⟨2, some (1, 0)⟩, ⟨1, none⟩] [] [.leaf] =
    none := by decide +kernel

end Canon.Sparse.Coverage.Examples
