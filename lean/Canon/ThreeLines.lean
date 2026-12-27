import Canon.Signed

/-!
Three indistinguishable wires between two distinguished endpoints.
One side acts on slots, the other on labels. Each Boolean tells whether
a transposition on that side is antisymmetric.
-/
namespace Canon.ThreeLines

def problem (left right : Bool) : Problem where
  n := 3
  m := 3
  input := [0, 1, 2]
  generators := [
    ⟨left,  [1, 0, 2], [0, 1, 2]⟩,
    ⟨left,  [0, 2, 1], [0, 1, 2]⟩,
    ⟨right, [0, 1, 2], [1, 0, 2]⟩,
    ⟨right, [0, 1, 2], [0, 2, 1]⟩]

def certificate (left right : Bool) : Certificate :=
  if left = right then
    ⟨[(0, 0), (0, 1), (1, 1), (1, 3), (3, 0)],
      ⟨[0, 1, 2], .positive, [], none⟩⟩
  else
    ⟨[(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2),
      (1, 3), (2, 0), (2, 2), (5, 0), (5, 3)],
      ⟨[0, 1, 2], .zero, [], some [0, 2]⟩⟩

/-- Kernel reduction checks all four choices of local sign. -/
theorem verified (left right : Bool) :
    Verified (problem left right) (certificate left right) := by
  apply verify_iff.mp
  rw [verify, Bool.and_eq_true, validInput_iff]
  constructor
  · simp [problem, ValidWord, Generator.Valid]
    decide +kernel
  · cases left <;> cases right <;> decide +kernel

/-- An odd loop exists exactly when the two local symmetries disagree. -/
theorem cancellation_iff (left right : Bool) :
    Reach (problem left right).steps (problem left right).root ([0, 1, 2], true) ↔
      left ≠ right := by
  rw [← show (problem left right).input = [0, 1, 2] from rfl,
    ← (verified left right).zero_iff]
  cases left <;> cases right <;> decide

/-- All local reorderings at one of the two vertices. -/
def permutations : List Word := [
  [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

theorem allPermutations {p : Word} :
    p ∈ permutations ↔ p.Perm (List.range 3) := by
  constructor
  · intro h
    have sound : ∀ x ∈ permutations, x.Perm (List.range 3) := by decide +kernel
    exact sound p h
  · intro h
    have length := h.length_eq.trans List.length_range
    have bounded : ∀ a ∈ p, a < 3 := fun _ ha => List.mem_range.mp (h.subset ha)
    match p with
    | [a, b, c] =>
      have complete : ∀ i j k : Fin 3, [i.val, j.val, k.val].Perm (List.range 3) →
          [i.val, j.val, k.val] ∈ permutations := by decide +kernel
      exact complete ⟨a, bounded a (by simp)⟩ ⟨b, bounded b (by simp)⟩
        ⟨c, bounded c (by simp)⟩ h
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at length

/-- A pullback at the first vertex and a pushforward at the second
preserve the identity wiring when the resulting word is unchanged. -/
def fixed (p q : Word) : Bool :=
  ((Generator.mk false p q).step ([0, 1, 2], false)).1 == [0, 1, 2]

def automorphisms : List (Word × Word) :=
  permutations.flatMap fun p =>
    (permutations.filter (fixed p)).map fun q => (p, q)

/-- Count the full scalar stabiliser independently of the size of the orbit.
The two vertices are distinguished and every incident internal edge has the same type. -/
theorem automorphisms_exact :
    automorphisms.Nodup ∧ automorphisms.length = 6 ∧
    ∀ p q, (p, q) ∈ automorphisms ↔
      p.Perm (List.range 3) ∧ q.Perm (List.range 3) ∧ fixed p q = true := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro p q
  simp [automorphisms, ← allPermutations]
end Canon.ThreeLines
