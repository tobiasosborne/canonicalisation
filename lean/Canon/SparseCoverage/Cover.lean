import Canon.SparseCoverage.Tree

/-!
# Local coverage rules

The list witnessing a cardinality lives in Prop. Checking a copy transports
its entire witness along one permutation, and checking a split adds counts.
No orbit of complete numberings is materialised at runtime.
-/

namespace Canon.Sparse.Coverage
open Count

def Size {α : Type} (n : Nat) (P : α → Prop) :=
  ∃ xs : List α, xs.Nodup ∧ xs.length = n ∧ ∀ a, a ∈ xs ↔ P a

namespace Size
variable {α β : Type} {P Q : α → Prop} {R : β → Prop} {m n : Nat}

theorem none (empty : ∀ a, ¬ P a) : Size 0 P :=
  ⟨[], by simp, rfl, fun a => by simp [empty a]⟩

theorem single (x : α) (only : ∀ a, P a ↔ a = x) : Size 1 P :=
  ⟨[x], by simp, rfl, fun a => by simp [only a]⟩

theorem witness (h : Size n P) (pos : 0 < n) : ∃ a, P a := by
  obtain ⟨xs, _, rfl, mem⟩ := h
  exact ⟨xs[0], (mem _).mp (List.getElem_mem _)⟩

theorem congr (h : Size n P) (eq : ∀ a, P a ↔ Q a) : Size n Q := by
  obtain ⟨xs, d, l, m⟩ := h
  exact ⟨xs, d, l, fun a => (m a).trans (eq a)⟩

theorem transport (h : Size n P) (f : α → β) (g : β → α)
    (send : ∀ a, P a → R (f a)) (back : ∀ b, R b → P (g b))
    (left : ∀ a, P a → g (f a) = a) (right : ∀ b, R b → f (g b) = b) : Size n R := by
  obtain ⟨xs, d, l, m⟩ := h
  refine ⟨xs.map f, ?_, by simpa using l, fun b => ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    refine d.imp_of_mem fun {a b} ha hb ne eq => ne ?_
    rw [← left _ ((m _).mp ha), eq, left _ ((m _).mp hb)]
  · rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact send _ ((m _).mp ha)
    · intro hb
      exact ⟨_, (m _).mpr (back _ hb), right _ hb⟩

theorem add (h : Size m P) (t : Size n Q) (apart : ∀ a, P a → Q a → False) :
    Size (m+n) (fun a => P a ∨ Q a) := by
  obtain ⟨xs, d, l, p⟩ := h
  obtain ⟨ys, e, k, q⟩ := t
  refine ⟨xs ++ ys, List.nodup_append.mpr ⟨d, e, fun a ha b hb eq => ?_⟩,
    by simp [l, k], fun x => by simp [p x, q x]⟩
  exact apart a ((p a).mp ha) ((q a).mp (eq ▸ hb))

theorem sum (F : Nat → α → Prop) (xs : List (Nat × Nat))
    (d : (xs.map Prod.fst).Nodup)
    (count : ∀ e ∈ xs, Size e.2 (F e.1))
    (disjoint : ∀ i j a, F i a → F j a → i = j) :
    Size (xs.map Prod.snd).sum (fun a => ∃ e ∈ xs, F e.1 a) := by
  induction xs with
  | nil => exact none (by simp)
  | cons e xs ih =>
    obtain ⟨ne, nd⟩ := List.nodup_cons.mp d
    have old := ih nd (fun t ht => count t (.tail _ ht))
    have head := count e (.head _)
    have both := head.add old (by
      rintro a first ⟨u, hu, second⟩
      exact ne (List.mem_map.mpr ⟨u, hu, disjoint _ _ _ second first⟩))
    rw [List.map_cons, List.sum_cons]
    exact both.congr fun a => by simp

end Size

structure Goal where
  vertices : Word
  trace : Word
  representative : Graph
  generators : List Gen

def Goal.key (q : Goal) : List Word :=
  q.trace :: q.representative.colours.toList :: q.representative.rows.toList

def Goal.Accounts (q : Goal) (l : Word) :=
  ∃ p, Generated q.generators p ∧ q.vertices.map p = l

structure Covered (g : Graph) (q : Goal) (s : Position) (count : Nat) : Prop where
  lower : ∀ l k, Leaf g s l k → q.key ≤ k
  copies : ∀ l, Leaf g s l q.key → q.Accounts l
  size : Size count (fun l => Leaf g s l q.key)

variable {g : Graph} {q : Goal} {s : Position} {m n u v : Nat} {l : Word}
  {p : Nat → Nat} {a : Gen}

theorem Covered.cut (strict : q.trace < s.colours.trace) : Covered g q s 0 := by
  have above {x k} (e : Leaf g s x k) : q.key < k := by
    obtain ⟨tr, le, rfl⟩ := e.shape
    exact List.cons_lt_cons_iff.mpr (.inl (List.not_le.mp fun h =>
      List.not_le.mpr strict (List.le_trans le.le h)))
  have none (x : Word) (e : Leaf g s x q.key) := List.lt_irrefl _ (above e)
  exact ⟨fun _ _ h => List.le_of_lt (above h), fun x h => False.elim (none x h), .none none⟩

theorem done_iff {k : List Word} (stop : s.rest = []) :
    Leaf g s l k ↔ l = s.chosen ∧ k = key g s := by
  constructor
  · intro e
    cases e with
    | done => exact ⟨rfl, rfl⟩
    | step m => exact absurd (target_sub m) (by simp [stop])
  · rintro ⟨rfl, rfl⟩
    exact .done stop

theorem Covered.done (stop : s.rest = []) (le : q.key ≤ key g s)
    (paths : q.key = key g s → q.Accounts s.chosen) :
    Covered g q s (if q.key = key g s then 1 else 0) := by
  refine ⟨fun _ _ e => (done_iff stop |>.mp e).2.symm ▸ le, fun x e => ?_, ?_⟩
  · obtain ⟨rfl, eq⟩ := (done_iff stop).mp e
    exact paths eq
  · split
    · rename_i eq
      exact .single s.chosen (fun _ => by simp [done_iff stop, eq])
    · rename_i ne
      exact .none fun _ e => ne ((done_iff stop).mp e).2

theorem Reach.back_fixed (r : Reach g s) (f : Iso g g p)
    (fixed : s.chosen.map p = s.chosen) : s.chosen.map (back g p) = s.chosen := by
  have eq : (s.chosen.map p).map (back g p) = s.chosen := by
    rw [List.map_map]
    refine (List.map_inj_left.mpr ?_).trans (List.map_id _)
    intro i hi
    exact f.left ((numbering.mem r.valid).mp (List.mem_append.mpr (.inl hi)))
  rwa [fixed] at eq

/-- An orbit edge sends all completions bijectively to the other child.
Only the forward edge has to be in the set of generators. -/
theorem Covered.copy (cg : g.Closed) (r : Reach g s) (mem : u ∈ s.target)
    (old : Covered g q (child g s u) n) (gen : a ∈ q.generators)
    (f : Iso g g (act a)) (fixed : s.chosen.map (act a) = s.chosen) (hit : act a u = v) :
    Covered g q (child g s v) n := by
  subst v
  have same := r.fixed cg f fixed
  have into := (same.targets r).subset (List.mem_map_of_mem mem)
  have fwd := same.child cg f r mem
  have rev := f.symm cg
  have back' := (r.fixed cg rev (r.back_fixed f fixed)).child cg rev r into
  rw [f.left (r.inside (target_sub mem))] at back'
  have pull {x k} (e : Leaf g (child g s (act a u)) x k) :=
    e.map cg rev (r.step into) back'
  have undo {x k} (e : Leaf g (child g s (act a u)) x k) :
      (x.map (back g (act a))).map (act a) = x := by
    rw [List.map_map]
    exact (List.map_inj_left.mpr fun _ m =>
      f.right ((e.numbered (r.step into)).mem.mp m)).trans (List.map_id _)
  refine ⟨fun _ _ e => old.lower _ _ (pull e), fun x e => ?_, ?_⟩
  · obtain ⟨b, hb, eq⟩ := old.copies _ (pull e)
    exact ⟨_, .step hb gen, by rw [← List.map_map, eq, undo e]⟩
  · exact old.size.transport (List.map (act a)) (List.map (back g (act a)))
      (fun _ e => e.map cg f (r.step mem) fwd) (fun _ => pull)
      (fun _ e => (e.numbered (r.step mem)).map_left f) (fun _ => undo)

theorem split_iff {k : List Word} (nonempty : s.target ≠ []) :
    Leaf g s l k ↔ ∃ i ∈ s.target, Leaf g (child g s i) l k := by
  constructor
  · intro e
    cases e with
    | done stop => exact False.elim (nonempty (target_empty.mpr stop))
    | step m next => exact ⟨_, m, next⟩
  · rintro ⟨_, m, e⟩
    exact .step m e

theorem Covered.split (r : Reach g s) (nonempty : s.target ≠ []) (rows : List (Nat × Nat))
    (full : (rows.map Prod.fst).Perm s.target)
    (all : ∀ e ∈ rows, Covered g q (child g s e.1) e.2) :
    Covered g q s (rows.map Prod.snd).sum := by
  have branches {x k} : Leaf g s x k ↔ ∃ e ∈ rows, Leaf g (child g s e.1) x k := by
    rw [split_iff nonempty]
    constructor
    · rintro ⟨i, m, leaf⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (full.symm.subset m)
      exact ⟨e, he, leaf⟩
    · rintro ⟨e, he, leaf⟩
      exact ⟨_, full.subset (List.mem_map_of_mem he), leaf⟩
  refine ⟨fun x k leaf => ?_, fun x leaf => ?_, ?_⟩
  · obtain ⟨e, he, next⟩ := branches.mp leaf
    exact (all e he).lower x k next
  · obtain ⟨e, he, next⟩ := branches.mp leaf
    exact (all e he).copies x next
  · have size := Size.sum (fun i y => Leaf g (child g s i) y q.key) rows
      (full.nodup_iff.mpr r.distinct) (fun e he => (all e he).size)
      (fun _ _ _ => Leaf.unique_child)
    exact size.congr fun _ => branches.symm

theorem Covered.forced (r : Reach g s) (one : s.target = [u])
    (next : Covered g q (child g s u) n) : Covered g q s n := by
  simpa using Covered.split (q := q) r (by simp [one]) [(u, n)]
    (by simp [one]) (by simpa using next)

end Canon.Sparse.Coverage
