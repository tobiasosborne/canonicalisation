import Canon.Signed
import Canon.Solve

/-!
# Bounded traversal for one generator

Only the root is compared with each successor. The reversed prefix supplies
the output in discovery order and is never searched. Injectivity on the
forward orbit is enough, even when the orbit is infinite.
-/

namespace Canon.Cyclic

variable {α : Type}

/-- Local cancellation suffices. No inverse on the ambient type is needed. -/
def InjectiveOnReach (g : α → α) (root : α) : Prop :=
  ∀ ⦃a b⦄, Reach [g] root a → Reach [g] root b → g a = g b → a = b

/-- Fuel includes the current state. With one slot left, still try the
closing step. The zero clause sees the first state that would not fit. -/
private def run [DecidableEq α] (g : α → α) (root : α) : Nat → α → List α → Option (List α)
  | 0, _, _ => none
  | fuel + 1, x, rev =>
    let y := g x
    if y = root then some (x :: rev).reverse
    else run g root fuel y (x :: rev)

/-- List the root once and stop just before its first return. -/
def walk [DecidableEq α] (g : α → α) (root : α) (budget : Nat) : Option (List α) :=
  run g root budget root []

/-- For n states, edge i takes state i to state i+1 by generator zero. -/
def edges (n : Nat) : List (Nat × Nat) :=
  (List.range (n - 1)).map fun i => (i, 0)

/-- Applying the generator pointwise rotates the simple list one place. -/
def IsCycle (g : α → α) (root : α) (xs : List α) : Prop :=
  xs.Nodup ∧ ∃ ys, xs = root :: ys ∧ xs.map g = ys ++ [root]

variable {g : α → α} {root x : α} {pre xs : List α} {budget : Nat}

/-- The predecessor list is exactly the prefix before the current state. -/
private structure Path (g : α → α) (root : α) (pre : List α) (x : α) : Prop where
  chain : pre ++ [x] = root :: pre.map g
  nodup : (pre ++ [x]).Nodup
  reachable : ∀ a ∈ pre ++ [x], Reach [g] root a

/-- A repeat away from the root would give the current state an earlier
occurrence, by cancelling the common generator on the two predecessors. -/
private theorem Path.fresh (path : Path g root pre x) (inj : InjectiveOnReach g root)
    (away : g x ≠ root) : g x ∉ pre ++ [x] := by
  intro old
  rw [path.chain] at old
  obtain ⟨a, ha, same⟩ := List.mem_map.mp ((List.mem_cons.mp old).resolve_left away)
  have eq := inj (path.reachable a (List.mem_append_left _ ha))
    (path.reachable x (by simp)) same
  exact (List.nodup_append.mp path.nodup).2.2 a ha x (by simp) eq

private theorem Path.extend (path : Path g root pre x) (inj : InjectiveOnReach g root)
    (away : g x ≠ root) : Path g root (pre ++ [x]) (g x) := by
  constructor
  · simpa only [List.map_append, List.map_singleton, List.cons_append] using
      congrArg (· ++ [g x]) path.chain
  · refine List.nodup_append.mpr ⟨path.nodup, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun eq => path.fresh inj away (eq ▸ ha)
  · refine List.forall_mem_append.mpr ⟨path.reachable, List.forall_mem_singleton.mpr ?_⟩
    exact .step (path.reachable x (by simp)) (by simp)

private theorem Path.close (path : Path g root pre x) (back : g x = root) :
    IsCycle g root (pre ++ [x]) :=
  ⟨path.nodup, pre.map g, path.chain, by simp [back]⟩

variable [DecidableEq α]

/-- The rotation equation supplies both the discovery edges and closure,
including the unrecorded final edge back to the root. -/
theorem IsCycle.checked (cycle : IsCycle g root xs) :
    checkOrbit [g] root (edges xs.length) = some xs := by
  obtain ⟨nd, ys, rfl, shifted⟩ := cycle
  refine checkOrbit_complete ⟨rfl, nd, by simp [edges], ?_⟩ ?_
  · intro i p k he
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp he
    simp [edges] at hi
    simp [edges, List.getElem?_range hi] at he
    obtain ⟨rfl, rfl⟩ := he
    have bound : i < (root :: ys).length := by simp; omega
    refine ⟨Nat.lt_succ_self _, _, g, List.getElem?_eq_getElem bound, rfl, ?_⟩
    rw [List.getElem?_cons_succ, ← List.getElem?_append_left (l₂ := [root]) hi, ← shifted,
      List.getElem?_map, List.getElem?_eq_getElem bound]
    rfl
  · intro a ha f hf
    obtain rfl := (List.mem_singleton.mp hf).symm
    have image := List.mem_map_of_mem (f := g) ha
    rw [shifted] at image
    simpa [or_comm] using image

private def Result (g : α → α) (root : α) (budget : Nat) : Option (List α) → Prop
  | some xs => IsCycle g root xs ∧ xs.length ≤ budget
  | none => ∃ ys : List α, ys.Nodup ∧ budget < ys.length ∧ ∀ y ∈ ys, Reach [g] root y

private theorem run_spec (inj : InjectiveOnReach g root) {rev : List α} {fuel : Nat}
    (path : Path g root rev.reverse x) (count : rev.length + fuel = budget) :
    Result g root budget (run g root fuel x rev) := by
  induction fuel generalizing rev x with
  | zero =>
    exact ⟨_, path.nodup, by simp [← count], path.reachable⟩
  | succ fuel ih =>
    simp only [run]
    split
    · rename_i back
      rw [List.reverse_cons]
      exact ⟨path.close back, by simp; omega⟩
    · rename_i away
      exact ih (by rw [List.reverse_cons]; exact path.extend inj away) (by simp; omega)

private theorem walk_spec (inj : InjectiveOnReach g root) :
    Result g root budget (walk g root budget) :=
  run_spec inj (rev := []) ⟨rfl, by simp, by simp [Reach.refl]⟩ (Nat.zero_add _)

/-- Success gives the ordered simple cycle and respects the state budget. -/
theorem walk_cycle (inj : InjectiveOnReach g root) (h : walk g root budget = some xs) :
    IsCycle g root xs ∧ xs.length ≤ budget := by
  have spec := walk_spec (budget := budget) inj
  rw [h] at spec
  exact spec

/-- The checker reconstructs the same list from just its length. -/
theorem walk_checked (inj : InjectiveOnReach g root) (h : walk g root budget = some xs) :
    checkOrbit [g] root (edges xs.length) = some xs :=
  (walk_cycle inj h).1.checked

theorem walk_exact (inj : InjectiveOnReach g root) (h : walk g root budget = some xs) :
    xs.Nodup ∧ xs.length ≤ budget ∧ ∀ a, a ∈ xs ↔ Reach [g] root a := by
  obtain ⟨nd, members⟩ := checkOrbit_exact (walk_checked inj h)
  exact ⟨nd, (walk_cycle inj h).2, members⟩

/-- The exhaustion criterion covers zero fuel and infinite orbits. -/
theorem walk_none_iff (inj : InjectiveOnReach g root) :
    walk g root budget = none ↔
      ∃ ys : List α, ys.Nodup ∧ budget < ys.length ∧ ∀ y ∈ ys, Reach [g] root y := by
  constructor
  · intro h
    have spec := walk_spec (budget := budget) inj
    rw [h] at spec
    exact spec
  · rintro ⟨ys, nd, big, reach⟩
    cases h : walk g root budget with
    | none => rfl
    | some xs =>
      obtain ⟨_, bound, members⟩ := walk_exact inj h
      have sub : ys ⊆ xs := fun {y} hy => (members y).mpr (reach y hy)
      exact absurd (Nat.le_trans (nd.length_le_of_subset sub) bound) (Nat.not_le.mpr big)

omit [DecidableEq α] in
/-- Any discovery tree for one generator must use this chain. A second
child of an earlier parent would duplicate the first child. -/
theorem edges_unique {es : List (Nat × Nat)} (tree : OrbitTree [g] root es xs) :
    es = edges xs.length := by
  suffices chain : ∀ i (hi : i < es.length), es[i] = (i, 0) by
    apply List.ext_getElem (by simp [edges, tree.length])
    intro i hi _
    simp [edges, chain i hi]
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have he := List.getElem?_eq_getElem hi
    generalize es[i] = e at he ⊢
    obtain ⟨p, k⟩ := e
    obtain ⟨hp, a, f, ha, hk, child⟩ := tree.edge i p k he
    simp [List.getElem?_singleton] at hk
    obtain ⟨rfl, rfl⟩ := hk
    suffices p = i by rw [this]
    apply Nat.eq_of_lt_succ_of_not_lt hp
    intro lt
    have earlier := List.getElem?_eq_getElem (Nat.lt_trans lt hi)
    rw [ih p lt _] at earlier
    obtain ⟨_, b, f', hb, hf', prev⟩ := tree.edge p p 0 earlier
    obtain rfl := Option.some.inj (ha.symm.trans hb)
    obtain rfl := Option.some.inj hf'
    have bound : p + 1 < xs.length := by rw [tree.length]; omega
    exact Nat.ne_of_lt (Nat.succ_lt_succ lt)
      ((tree.nodup.getElem?_inj bound).mp (prev.trans child.symm))

/-- Agreement with FIFO search includes discovery order and exhaustion. -/
theorem walk_eq_search (inj : InjectiveOnReach g root) :
    walk g root budget = search [g] root budget := by
  cases h : walk g root budget with
  | none => exact (search_none_iff.mpr ((walk_none_iff inj).mp h)).symm
  | some xs =>
    obtain ⟨ys, hs, perm⟩ :=
      (search_of_checkOrbit (walk_checked inj h)).mpr (walk_cycle inj h).2
    obtain ⟨_, _, checked⟩ := search_discovery hs
    rw [edges_unique (checkOrbit_iff.mp checked).1, perm.length_eq, walk_checked inj h] at checked
    exact checked.trans hs.symm

section Signed

variable {p : Problem} {gen : Generator} {states : List State}

/-- Valid permutations cancel on reachable words, including the parity bit. -/
theorem step_injective (hp : p.Valid) (single : p.generators = [gen]) :
    InjectiveOnReach gen.step p.root := by
  have steps : p.steps = [gen.step] := by simp [Problem.steps, single]
  intro a b ha hb
  rw [← steps] at ha hb
  exact (hp.2 gen (by simp [single])).step_injective (hp.reachable ha) (hp.reachable hb)

theorem step_none_iff (hp : p.Valid) (single : p.generators = [gen]) :
    walk gen.step p.root budget = none ↔ OverBudget p budget := by
  rw [walk_none_iff (step_injective hp single), OverBudget, Problem.steps, single]
  rfl

/-- The signed walk supplies the ordinary extractor with a closed chain
from the positive root. Its certificate passes the full verifier. -/
theorem step_verified (hp : p.Valid) (single : p.generators = [gen])
    (h : walk gen.step p.root budget = some states) :
    ∃ c, Extract.extract (edges states.length) states = some c ∧ verify p c = true := by
  have checked := walk_checked (step_injective hp single) h
  have steps : p.steps = [gen.step] := by simp [Problem.steps, single]
  rw [← steps] at checked
  obtain ⟨tree, closed⟩ := checkOrbit_iff.mp checked
  exact Extract.extract_verified hp tree closed

end Signed

-- Even a fixed root costs one state. Closing the cycle costs nothing.
example : walk id (7 : Nat) 0 = none := by decide
example : walk id (7 : Nat) 1 = some [7] := by decide

private def advance (i : Nat) := (i + 1) % 3

example : walk advance 2 2 = none := by decide
example : walk advance 2 3 = some [2, 0, 1] := by decide
example : checkOrbit [advance] 2 (edges 3) = some [2, 0, 1] := by decide
example : checkOrbit [advance] 2 [(0, 0), (0, 0)] = none := by decide

-- An unchanged word with flipped parity is still a new state.
private def oddIdentity : Generator := ⟨true, [], []⟩

example : walk oddIdentity.step ([], false) 1 = none := by decide
example : walk oddIdentity.step ([], false) 2 = some [([], false), ([], true)] := by decide
example : checkOrbit [oddIdentity.step] ([], false) [] = none := by decide

-- The word returns after three steps, the signed root only after six.
private def signedRotation : Generator := ⟨true, [0], [1, 2, 0]⟩

example : walk signedRotation.step ([1], false) 5 = none := by decide
example : walk signedRotation.step ([1], false) 6 = some
    [([1], false), ([2], true), ([0], false), ([1], true), ([2], false), ([0], true)] := by decide
example : (walk signedRotation.step ([1], false) 6).bind (fun xs =>
    Extract.extract (edges xs.length) xs) =
    some ⟨edges 6, ⟨[0], .zero, [0, 0], some [0, 0, 0, 0, 0]⟩⟩ := by decide

-- Without injectivity a tail can enter a cycle that excludes the root.
example : walk (fun _ => 1) (0 : Nat) 2 = none ∧
    search [fun _ => 1] (0 : Nat) 2 = some [0, 1] := by decide

end Canon.Cyclic
