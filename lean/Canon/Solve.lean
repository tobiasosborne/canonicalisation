import Canon.Search
import Canon.Extract
import Canon.Existence

/-!
A verified small-instance producer. The checker never calls this procedure.
The Rust implementation records each first discovery immediately. This Lean
reference reconstructs the edges in a separate pass over the discovered states.
-/

namespace Canon

inductive Outcome where
  | invalid
  | exhausted
  | ok (certificate : Certificate)
  deriving Repr, DecidableEq

private def produce (p : Problem) (budget : Nat) : Option Certificate := do
  let xs ← search p.steps p.root budget
  let es ← discoveryEdges p.steps xs
  Extract.extract es xs

/-- Validate before charging the positive root to the budget. -/
def solve (p : Problem) (budget : Nat) : Outcome :=
  if validInput p.n p.m p.input p.generators then
    match produce p budget with
    | none => .exhausted
    | some c => .ok c
  else .invalid

/-- A witness to exhaustion consists of more distinct reachable states than fit. -/
def OverBudget (p : Problem) (budget : Nat) : Prop :=
  ∃ ys : List State, ys.Nodup ∧ budget < ys.length ∧ ∀ y ∈ ys, Reach p.steps p.root y

variable {p : Problem} {budget : Nat} {c : Certificate}

/-- A successful traversal cannot fail in either producer postprocessing pass. -/
private theorem produce_of_search {xs : List State} (hp : p.Valid)
    (h : search p.steps p.root budget = some xs) :
    ∃ c, produce p budget = some c ∧ verify p c = true ∧ c.edges.length + 1 ≤ budget := by
  obtain ⟨es, edges, checked⟩ := search_discovery h
  obtain ⟨tree, closed⟩ := checkOrbit_iff.mp checked
  obtain ⟨cert, out, verified⟩ := Extract.extract_verified hp tree closed
  refine ⟨cert, by simp [produce, h, edges, out], verified, ?_⟩
  have heq : cert.edges = es := by
    simp only [Extract.extract, Option.bind_eq_bind, Option.bind_eq_some_iff,
      pure, Option.some.injEq] at out
    obtain ⟨_, _, _, _, rfl⟩ := out
    rfl
  rw [heq, ← tree.length]
  exact (search_exact h).2.1

/-- Total functional specification of all three outcomes, including the state limit. -/
theorem solve_spec (p : Problem) (budget : Nat) :
    match solve p budget with
    | .invalid => ¬p.Valid
    | .exhausted => p.Valid ∧ OverBudget p budget
    | .ok c => verify p c = true ∧ c.edges.length + 1 ≤ budget := by
  unfold solve
  by_cases hp : p.Valid
  · rw [ite_eq_left (validInput_iff.mpr hp)]
    cases hs : search p.steps p.root budget with
    | none =>
      have hn : produce p budget = none := by simp [produce, hs]
      rw [hn]
      exact ⟨hp, search_none_iff.mp hs⟩
    | some xs =>
      obtain ⟨_, issued, accepted⟩ := produce_of_search hp hs
      rw [issued]
      exact accepted
  · rw [ite_eq_right (fun h => hp (validInput_iff.mp h))]
    exact hp

theorem solve_verified (h : solve p budget = .ok c) :
    Verified p c ∧ c.edges.length + 1 ≤ budget := by
  have spec := solve_spec p budget
  rw [h] at spec
  exact ⟨verify_iff.mp spec.1, spec.2⟩

theorem solve_invalid_iff : solve p budget = .invalid ↔ ¬p.Valid := by
  constructor
  · intro h
    have spec := solve_spec p budget
    rw [h] at spec
    exact spec
  · intro hv
    have invalid := fun h => hv (validInput_iff.mp h)
    rw [solve, ite_eq_right invalid]

theorem solve_exhausted_iff :
    solve p budget = .exhausted ↔ p.Valid ∧ OverBudget p budget := by
  constructor
  · intro h
    have spec := solve_spec p budget
    rw [h] at spec
    exact spec
  · rintro ⟨hp, hover⟩
    have hs : search p.steps p.root budget = none := search_none_iff.mpr hover
    simp [solve, validInput_iff.mpr hp, produce, hs]

/-- Independently of the size of the generating group, this budget always suffices.
It is an upper bound for reasoning, not a recommended allocation. -/
theorem solve_sufficient (hp : p.Valid) (fit : 2 * p.m ^ p.n ≤ budget) :
    ∃ c, solve p budget = .ok c ∧ Verified p c := by
  cases h : solve p budget with
  | invalid => exact absurd hp (solve_invalid_iff.mp h)
  | exhausted =>
    obtain ⟨ys, nd, big, reach⟩ := (solve_exhausted_iff.mp h).2
    obtain ⟨zs, len, cover⟩ := Existence.reach_cover hp
    have sub : ys ⊆ zs := fun {y} hy => cover _ (reach _ hy)
    have bound := nd.length_le_of_subset sub
    rw [len] at bound
    exact absurd (Nat.le_trans bound fit) (Nat.not_le.mpr big)
  | ok cert => exact ⟨cert, rfl, (solve_verified h).1⟩

/-- A proof from any producer pins down the exact search budget threshold. -/
theorem Verified.exhausted_iff (v : Verified p c) :
    solve p budget = .exhausted ↔ budget < c.edges.length + 1 := by
  obtain ⟨xs, tree, members⟩ := v.coverage
  rw [solve_exhausted_iff, ← tree.length]
  constructor
  · rintro ⟨_, ys, nd, big, reach⟩
    have sub : ys ⊆ xs := fun {y} hy => (members y).mpr (reach _ hy)
    exact Nat.lt_of_lt_of_le big (nd.length_le_of_subset sub)
  · intro h
    exact ⟨v.valid, xs, tree.nodup, h, fun y => (members y).mp⟩

end Canon
