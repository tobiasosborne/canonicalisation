import Canon.SparseCoverage.Existence

/-!
# Completeness with redundant branches removed

Construct a replay stream for any minimum leaf. Whenever a branch contains
another tie, copy the whole branch from the child on the chosen route.
Only losing branches and the single winning route need direct visits.
All existence statements here live in Prop.
-/

namespace Canon.Sparse.Coverage
open Count

variable {g : Graph} {q : Goal} {s : Position} {visit : Visit}
  {i u v : Nat} {xs : Word} {done : Rows}

private def CanVisit (visit : Visit) (i : Nat) :=
  ∃ tape : Tape, ∃ n, ∀ rest : Tape, visit i (tape ++ rest) = some (n, rest)

private def CanRead (q : Goal) (s : Position) (visit : Visit) (done : Rows) (i : Nat) :=
  ∃ step : Step, step.vertex = i ∧ ∃ tape : Tape, ∃ n, ∀ rest : Tape,
    readStep q s visit step done (tape ++ rest) = some (n, rest)

private def CanScan (q : Goal) (s : Position) (visit : Visit) (done : Rows) (xs : Word) :=
  ∃ steps : List Step, steps.map Step.vertex = xs ∧ ∃ tape : Tape, ∃ out : Rows,
    ∀ rest : Tape, scan q s visit steps done (tape ++ rest) = some (out, rest)

private theorem CanVisit.direct (h : CanVisit visit i) : CanRead q s visit done i := by
  obtain ⟨tape, n, read⟩ := h
  exact ⟨⟨i, none⟩, rfl, tape, n, read⟩

private theorem can_copy {n : Nat} (old : (u, n) ∈ done) {a : Gen}
    (gen : a ∈ q.generators) (fixed : s.chosen.map (act a) = s.chosen)
    (send : act a u = v) : CanRead q s visit done v := by
  obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp gen
  have ok : s.chosen.all (fun v => act a v == v) = true := by
    refine List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr ?_
    exact List.map_inj_left.mp (fixed.trans (List.map_id _).symm) x hx
  cases h : done.find? (fun e => e.1 == u) with
  | none => exact False.elim ((List.find?_eq_none.mp h) _ old (by simp))
  | some e =>
    refine ⟨⟨v, some (u, i)⟩, rfl, [], e.2, fun rest => ?_⟩
    simp [readStep, h, hit, send]
    simpa using ok

private theorem scan_cons {step : Step} {tape : Tape} {n : Nat}
    (read : ∀ rest : Tape, readStep q s visit step done (tape ++ rest) = some (n, rest))
    (tail : CanScan q s visit ((step.vertex, n) :: done) xs) :
    CanScan q s visit done (step.vertex :: xs) := by
  obtain ⟨steps, eq, next, out, consume⟩ := tail
  refine ⟨step :: steps, by simp [eq], tape ++ next, out, fun rest => ?_⟩
  simp [scan, List.append_assoc, read, consume]

private theorem scan_exists
    (ready : ∀ i ∈ xs, ∀ rows : Rows, done ⊆ rows → CanRead q s visit rows i) :
    CanScan q s visit done xs := by
  induction xs generalizing done with
  | nil => exact ⟨[], rfl, [], done, fun _ => rfl⟩
  | cons i xs ih =>
    obtain ⟨step, rfl, tape, k, read⟩ := ready i (.head _) done (fun {_} h => h)
    refine scan_cons read (ih ?_)
    exact fun j m rows sub => ready j (.tail _ m) rows (fun {_} h => sub (.tail _ h))

/-- The selected leaf must occur in every directly visited subtree that
contains any tie. This is automatic on a losing branch. -/
private structure Aim (g : Graph) (q : Goal) (s : Position) : Prop where
  lower : ∀ x y, Leaf g s x y → q.key ≤ y
  first : ∀ x, Leaf g s x q.key → Leaf g s q.vertices q.key

private def Enters (g : Graph) (q : Goal) (s : Position) (visit : Visit) :=
  ∀ i ∈ s.target, Aim g q (child g s i) → CanVisit visit i

private theorem branch_exists (r : Reach g s) (aim : Aim g q s) (nonempty : s.target ≠ [])
    (enough : Sufficient g q.vertices q.generators)
    (go : Enters g q s visit) :
    ∃ choice : Word, choice.Perm s.target ∧ CanScan q s visit [] choice := by
  have lower (i : Nat) (m : i ∈ s.target) (x y) (e : Leaf g (child g s i) x y) :=
    aim.lower x y (.step m e)
  by_cases winning : ∃ x, Leaf g s x q.key
  · obtain ⟨x, hit⟩ := winning
    obtain ⟨u, m, base⟩ := (split_iff nonempty).mp (aim.first x hit)
    obtain ⟨tape, n, read⟩ := go u m ⟨lower u m, fun _ _ => base⟩
    refine ⟨u :: s.target.erase u, (List.perm_cons_erase m).symm, ?_⟩
    have direct : ∀ rest, readStep q s visit ⟨u, none⟩ [] (tape ++ rest) = some (n, rest) := read
    refine scan_cons direct (scan_exists ?_)
    intro v hv rows sub
    have into := List.erase_subset hv
    by_cases tied : ∃ l, Leaf g (child g s v) l q.key
    · obtain ⟨l, other⟩ := tied
      obtain ⟨_, _, eq⟩ := base.shape
      obtain ⟨_, _, eq'⟩ := other.shape
      have same := (List.cons.inj (eq.symm.trans eq')).2
      obtain ⟨a, ha, fixed, send⟩ := enough s.chosen u v l base.chosen other.chosen
        (other.numbered (r.step into)) same
      exact can_copy (sub (.head _)) ha fixed send
    · exact (go _ into ⟨lower _ into, fun y e => False.elim (tied ⟨y, e⟩)⟩).direct
  · refine ⟨s.target, .refl _, scan_exists ?_⟩
    intro i m _ _
    exact (go i m ⟨lower _ m, fun y e => False.elim (winning ⟨y, .step m e⟩)⟩).direct

private theorem stream_exists (r : Reach g s) (aim : Aim g q s)
    (enough : Sufficient g q.vertices q.generators) (fuel : Nat) (len : s.rest.length < fuel) :
    ∃ tape : Tape, ∃ n, ∀ rest : Tape, replay g q fuel s (tape ++ rest) = some (n, rest) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    let visit : Visit := fun i => replay g q fuel (child g s i)
    have go : Enters g q s visit := fun i m a =>
      ih (r.step m) a (by have := child_size g m; omega)
    cases eq : s.target with
    | nil =>
      have stop := target_empty.mp eq
      have le := aim.lower _ _ (.done stop)
      by_cases same : q.key = key g s
      · have hit : Leaf g s s.chosen q.key := by rw [same]; exact .done stop
        have first := ((done_iff stop).mp (aim.first _ hit)).1
        refine ⟨[.leaf], 1, fun rest => ?_⟩
        simp [replay, eq, finish, same, tied, first, List.lt_irrefl]
      · have strict := List.not_le.mp fun rev => same (List.le_antisymm le rev)
        exact ⟨[.leaf], 0, fun rest => by simp [replay, eq, finish, strict]⟩
    | cons i more =>
      cases more with
      | nil =>
        have m : i ∈ s.target := by simp [eq]
        have down : Aim g q (child g s i) := by
          refine ⟨fun _ _ e => aim.lower _ _ (.step m e), fun x e => ?_⟩
          have via := (split_iff (by simp [eq] : s.target ≠ [])).mp
            (aim.first x (.step m e))
          simpa [eq] using via
        obtain ⟨tape, n, read⟩ := go _ m down
        exact ⟨tape, n, fun rest => by simpa only [replay, eq, visit] using read rest⟩
      | cons j more =>
        obtain ⟨choice, perm, steps, chosen, tape, out, read⟩ :=
          branch_exists r aim (by simp [eq]) enough go
        have all : (steps.map Step.vertex).mergeSort = s.target.mergeSort := by
          rw [chosen]
          exact sorted_iff.mpr perm
        refine ⟨.split steps :: tape, (out.map Prod.snd).sum, fun rest => ?_⟩
        rw [replay, eq]
        change branch q s visit (.split steps :: (tape ++ rest)) = _
        rw [branch, ite_eq_left all, read]
        rfl

theorem Size.positive {α : Type} {P : α → Prop} {n : Nat} (t : Size n P) {a : α} (ha : P a) :
    0 < n := by
  obtain ⟨_, _, rfl, contains⟩ := t
  exact List.length_pos_of_mem ((contains _).mpr ha)

/-- For any chosen minimum there is an accepting stream with at most n²
generator tables. Neither its proof size nor the producer runtime is
asserted to be polynomial. -/
theorem complete {l : Word} {k : List Word} (cg : g.Closed) (win : Least g (start g) l k) :
    ∃ c : Certificate, check g c = true ∧ c.goal.vertices = l ∧ c.goal.key = k ∧
      c.generators.length ≤ g.n * g.n := by
  have base := win.1.numbered .root
  obtain ⟨gs, len, legal, enough⟩ := sufficient_exists cg base
  obtain ⟨tr, _, shape⟩ := win.1.shape
  let q : Goal := ⟨l, tr, display g l, gs⟩
  have eq : q.key = k := by simp [q, Goal.key, shape, code, display]
  have hit : Leaf g (start g) q.vertices q.key := eq.symm ▸ win.1
  have aim : Aim g q (start g) := ⟨fun x y e => by rw [eq]; exact win.2 x y e, fun _ _ => hit⟩
  obtain ⟨tape, n, read⟩ := stream_exists .root aim enough (g.n + 1) (by simp [start])
  have replayed : replay g q (g.n+1) (start g) tape = some (n, []) := by simpa using read []
  have count := (replay_sound cg (fun t m => (legal t m).2) .root replayed).size
  let c : Certificate := ⟨positions l, display g l, tr, gs, n, tape⟩
  have same : c.goal = q := by simp [c, q, Certificate.goal, base.inverse_inverse]
  refine ⟨c, ?_, by rw [same], by rw [same, eq], len⟩
  simp only [check, same, Bool.and_eq_true, closed_iff, checkIso_iff, List.all_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨⟨⟨cg, by simp [c, positions, table, base.len], display_iso base⟩, legal⟩,
    count.positive hit⟩, replayed⟩

/-- Resource completeness of the executable typed checker. -/
theorem has_certificate : g.Closed ↔ ∃ c : Certificate, ∃ budget,
    ∀ limit ≥ budget, bounded g c limit = some true := by
  constructor
  · intro cg
    obtain ⟨_, _, win⟩ := least_exists g (start g)
    obtain ⟨c, ok, _⟩ := complete cg win
    exact ⟨c, c.proof.length, fun _ le => within.mpr ⟨le, ok⟩⟩
  · rintro ⟨c, budget, works⟩
    exact (sound (within.mp (works budget (Nat.le_refl _))).2).graph

end Canon.Sparse.Coverage
