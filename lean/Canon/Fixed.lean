import Canon.Solve

/-! If all generators fix the unsigned input, only the parity bit can move. -/
namespace Canon.Fixed

def fixesInput (p : Problem) : Bool :=
  p.generators.all fun g => (g.step p.root).1 == p.input

/-- Applicable after input validation. The first negative generator suffices. -/
def certificate (p : Problem) : Certificate :=
  match p.generators.findIdx? Generator.negative with
  | none => ⟨[], ⟨p.input, .positive, [], none⟩⟩
  | some i => ⟨[(0, i)], ⟨p.input, .zero, [], some [i]⟩⟩

variable {p : Problem}

theorem fixesInput_iff :
    fixesInput p = true ↔ ∀ g ∈ p.generators, ∀ b,
      g.step (p.input, b) = (p.input, b ^^ g.negative) := by
  simp only [fixesInput, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h g hg b
    exact Prod.ext (h g hg) rfl
  · exact fun h g hg => congrArg Prod.fst (h g hg false)

theorem accepted (hv : p.Valid) (fixed : fixesInput p = true) :
    verify p (certificate p) = true := by
  have act := fixesInput_iff.mp fixed
  rw [verify, Bool.and_eq_true]
  refine ⟨validInput_iff.mpr hv, ?_⟩
  unfold certificate
  cases hidx : p.generators.findIdx? Generator.negative with
  | none =>
    have even := List.findIdx?_eq_none_iff.mp hidx
    have replay : checkOrbit p.steps p.root [] = some [p.root] := by
      apply checkOrbit_complete
      · exact ⟨rfl, by simp, rfl, by simp⟩
      · intro x hx f hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        obtain rfl := List.mem_singleton.mp hx
        rw [List.mem_singleton, Problem.root, act g hg, even g hg]
        rfl
    simp only [replay]
    simp [checkAnswer, checkPaths, walk, Sign.allows, Problem.root]
  | some i =>
    obtain ⟨hi, hneg, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
    let g := p.generators[i]
    have index : p.steps[i]? = some g.step := by
      simp [Problem.steps, List.getElem?_eq_getElem hi, g]
    have move : g.step p.root = (p.input, true) := by
      rw [Problem.root, act g (List.getElem_mem hi)]
      exact congrArg (Prod.mk p.input) ((Bool.false_xor g.negative).trans hneg)
    have replay : checkOrbit p.steps p.root [(0, i)] =
        some [p.root, (p.input, true)] := by
      apply checkOrbit_complete
      · refine ⟨rfl, by simp [Problem.root], rfl, ?_⟩
        rintro (_ | j) y k he
        · simp at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨by decide, p.root, g.step, rfl, index, by simp [move]⟩
        · simp at he
      · intro x hx f hf
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
        simp [Problem.root] at hx
        rcases hx with rfl | rfl <;>
          rw [act a ha] <;> cases a.negative <;> simp [Problem.root]
    simp only [replay]
    change g.step (p.input, false) = _ at move
    simp [checkAnswer, checkPaths, walk, index, move, Sign.allows, Problem.root]

end Canon.Fixed
