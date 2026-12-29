import Canon.SparseCoverage.Cover

/-!
# Replay a finite preorder stream

One command for each visited refinement node. Each split specifies every
eligible vertex exactly once. A visit reads subsequent commands, a copy can
refer only to a processed sibling and consumes no child commands. Forced
positions consume no command. Fuel bounds recursion by the number of vertices.
-/

namespace Canon.Sparse.Coverage
open Count

structure Step where
  vertex : Nat
  copy : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

inductive Block where
  | cut
  | leaf
  | split (steps : List Step)
  deriving Repr, DecidableEq

abbrev Tape := List Block
abbrev Rows := List (Nat × Nat)
abbrev Visit := Nat → Tape → Option (Nat × Tape)

def Goal.legal (g : Graph) (q : Goal) :=
  ∀ a ∈ q.generators, Iso g g (act a)

def seen (g : Graph) (q : Goal) (s : Position) (rows : Rows) :=
  ∀ e ∈ rows, e.1 ∈ s.target ∧ Covered g q (child g s e.1) e.2

def GoodVisit (g : Graph) (q : Goal) (s : Position) (visit : Visit) :=
  ∀ i ∈ s.target, ∀ tape n rest, visit i tape = some (n, rest) → Covered g q (child g s i) n

def readStep (q : Goal) (s : Position) (visit : Visit) (step : Step)
    (done : Rows) (tape : Tape) : Option (Nat × Tape) :=
  match step.copy with
  | none => visit step.vertex tape
  | some (u, i) => do
    let row ← done.find? fun e => e.1 == u
    let gen ← q.generators[i]?
    if act gen u = step.vertex ∧ s.chosen.all (fun v => act gen v == v) then
      some (row.2, tape)
    else none

def scan (q : Goal) (s : Position) (visit : Visit) :
    List Step → Rows → Tape → Option (Rows × Tape)
  | [], done, tape => some (done, tape)
  | step :: steps, done, tape => do
    let (n, rest) ← readStep q s visit step done tape
    scan q s visit steps ((step.vertex, n) :: done) rest

def tied (q : Goal) (l : Word) : Bool :=
  q.vertices == l || q.generators.any fun a => q.vertices.map (act a) == l

def finish (g : Graph) (q : Goal) (s : Position) : Tape → Option (Nat × Tape)
  | .cut :: tail => if q.trace < s.colours.trace then some (0, tail) else none
  | .leaf :: tail =>
    let k := key g s
    if q.key < k then some (0, tail)
    else if q.key = k ∧ tied q s.chosen then some (1, tail)
    else none
  | _ => none

def branch (q : Goal) (s : Position) (visit : Visit) : Tape → Option (Nat × Tape)
  | .cut :: tail => if q.trace < s.colours.trace then some (0, tail) else none
  | .split steps :: tail =>
    if (steps.map Step.vertex).mergeSort = s.target.mergeSort then
      (scan q s visit steps [] tail).map fun out => ((out.1.map Prod.snd).sum, out.2)
    else none
  | _ => none

def replay (g : Graph) (q : Goal) : Nat → Position → Tape → Option (Nat × Tape)
  | 0, _, _ => none
  | fuel + 1, s, tape =>
    let visit : Visit := fun i => replay g q fuel (child g s i)
    match s.target with
    | [] => finish g q s tape
    | [i] => visit i tape
    | _ => branch q s visit tape

variable {g : Graph} {q : Goal} {s : Position} {visit : Visit} {step : Step}
  {done out : Rows} {tape rest : Tape} {n fuel : Nat} {steps : List Step}

private theorem readStep_sound (cg : g.Closed) (legal : q.legal g) (r : Reach g s)
    (go : GoodVisit g q s visit) (m : step.vertex ∈ s.target) (ok : seen g q s done)
    (read : readStep q s visit step done tape = some (n, rest)) :
    Covered g q (child g s step.vertex) n := by
  rw [readStep] at read
  split at read
  · exact go _ m _ _ _ read
  · rename_i u i _
    simp only [bind, Option.bind_eq_some_iff] at read
    obtain ⟨row, found, gen, hit, eq⟩ := read
    split at eq
    · rename_i h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      obtain ⟨parent, sub⟩ := ok _ (List.mem_of_find?_eq_some found)
      have source : row.1 = u := by simpa using List.find?_some found
      have fixed : s.chosen.map (act gen) = s.chosen :=
        (List.map_inj_left.mpr fun v hv =>
          beq_iff_eq.mp (List.all_eq_true.mp h.2 v hv)).trans (List.map_id _)
      have mem := List.mem_of_getElem? hit
      exact Covered.copy cg r parent sub mem (legal _ mem) fixed (source ▸ h.1)
    · contradiction

private theorem scan_sound (cg : g.Closed) (legal : q.legal g) (r : Reach g s)
    (go : GoodVisit g q s visit) (m : ∀ step ∈ steps, step.vertex ∈ s.target)
    (ok : seen g q s done) (read : scan q s visit steps done tape = some (out, rest)) :
    seen g q s out ∧ (out.map Prod.fst).Perm (steps.map Step.vertex ++ done.map Prod.fst) := by
  induction steps generalizing done tape with
  | nil =>
    simp [scan] at read
    obtain ⟨rfl, rfl⟩ := read
    exact ⟨ok, .refl _⟩
  | cons st steps ih =>
    simp only [scan, bind, Option.bind_eq_some_iff] at read
    obtain ⟨⟨k, more⟩, first, next⟩ := read
    have mem := m st (.head _)
    have proof := readStep_sound cg legal r go mem ok first
    have seen' : seen g q s ((st.vertex, k) :: done) :=
      List.forall_mem_cons.mpr ⟨⟨mem, proof⟩, ok⟩
    obtain ⟨final, perm⟩ := ih (fun t ht => m t (.tail _ ht)) seen' next
    exact ⟨final, perm.trans List.perm_middle⟩

private theorem finish_sound (stop : s.rest = [])
    (read : finish g q s tape = some (n, rest)) : Covered g q s n := by
  unfold finish at read
  split at read
  · split at read
    · rename_i strict
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
      exact .cut strict
    · contradiction
  · dsimp only at read
    split at read
    · rename_i strict
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
      have ne : q.key ≠ key g s := fun eq => List.lt_irrefl _ (eq ▸ strict)
      simpa only [ite_eq_right ne] using Covered.done stop (List.le_of_lt strict)
        (fun eq => False.elim (ne eq))
    · split at read
      · rename_i h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
        obtain ⟨eq, paths⟩ := h
        have gen : q.Accounts s.chosen := by
          simp only [tied, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at paths
          rcases paths with same | ⟨a, mem, hit⟩
          · exact ⟨_, .one, by simpa using same⟩
          · exact ⟨_, .step .one mem, hit⟩
        have le : q.key ≤ key g s := eq ▸ List.le_refl _
        simpa only [ite_eq_left eq] using Covered.done stop le (fun _ => gen)
      · contradiction
  · contradiction

private theorem branch_sound (cg : g.Closed) (legal : q.legal g) (r : Reach g s)
    (go : GoodVisit g q s visit) (nonempty : s.target ≠ [])
    (read : branch q s visit tape = some (n, rest)) : Covered g q s n := by
  unfold branch at read
  split at read
  · split at read
    · rename_i strict
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
      exact .cut strict
    · contradiction
  · split at read
    · rename_i eq
      obtain ⟨⟨rows, more⟩, consumed, final⟩ := Option.map_eq_some_iff.mp read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj final
      have full := sorted_iff.mp eq
      obtain ⟨covered, perm⟩ := scan_sound cg legal r go
        (fun _ m => full.subset (List.mem_map_of_mem m))
        (by simp [seen]) consumed
      simp only [List.map_nil, List.append_nil] at perm
      exact .split r nonempty rows (perm.trans full) (fun u hu => (covered u hu).2)
    · contradiction
  · contradiction

theorem replay_sound (cg : g.Closed) (legal : q.legal g) (r : Reach g s)
    (read : replay g q fuel s tape = some (n, rest)) : Covered g q s n := by
  induction fuel generalizing s tape n rest with
  | zero => contradiction
  | succ fuel ih =>
    rw [replay] at read
    dsimp only at read
    split at read
    · rename_i empty
      exact finish_sound (target_empty.mp empty) read
    · rename_i i eq
      exact .forced r eq (ih (r.step (by simp [eq])) read)
    · rename_i nonempty _
      exact branch_sound cg legal r (fun _ m _ _ _ => ih (r.step m)) nonempty read

end Canon.Sparse.Coverage
