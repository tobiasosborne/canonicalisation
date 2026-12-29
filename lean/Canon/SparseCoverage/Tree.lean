import Canon.SparseCoverage.Refine

/-!
# The full, unpruned tree

A position numbers a prefix of the vertices. All vertices in the first
remaining cell are possible next vertices. A singleton consumes a vertex
without a new round of refinement. No choice or omission in the producer
appears in this definition.
-/

namespace Canon.Sparse.Coverage
open Count

structure Position where
  chosen : Word
  rest : Word
  colours : Colours

def start (g : Graph) : Position :=
  ⟨[], List.range g.n, refine g g.n ⟨g.colours, []⟩⟩

def Position.target (s : Position) : Word :=
  let name := act s.colours.names
  let low := ((s.rest.map name).min?).getD 0
  s.rest.filter fun i => name i == low

def child (g : Graph) (s : Position) (v : Nat) : Position :=
  ⟨s.chosen ++ [v], s.rest.erase v,
   if s.target.length = 1 then s.colours else refine g g.n (pin g s.colours v)⟩

def Position.Valid (g : Graph) (s : Position) := numbering g (s.chosen ++ s.rest)

inductive Reach (g : Graph) : Position → Prop
  | root : Reach g (start g)
  | step {s : Position} {v : Nat} : Reach g s → v ∈ s.target → Reach g (child g s v)

def key (g : Graph) (s : Position) := s.colours.trace :: code g s.chosen

inductive Leaf (g : Graph) : Position → Word → List Word → Prop
  | done {s : Position} : s.rest = [] → Leaf g s s.chosen (key g s)
  | step {s : Position} {v : Nat} {l : Word} {k : List Word} :
      v ∈ s.target → Leaf g (child g s v) l k → Leaf g s l k

variable {g h : Graph} {p : Nat → Nat} {s t : Position} {i j : Nat} {l : Word}
  {k : List Word}

theorem target_sub (m : i ∈ s.target) : i ∈ s.rest := (List.mem_filter.mp m).1

theorem target_empty : s.target = [] ↔ s.rest = [] := by
  constructor
  · intro empty
    cases hit : (s.rest.map (act s.colours.names)).min? with
    | none => simpa using List.min?_eq_none_iff.mp hit
    | some a =>
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp (List.min?_mem hit)
      have m : v ∈ s.target := List.mem_filter.mpr ⟨hv, by simp [hit, eq]⟩
      simp [empty] at m
  · intro empty
    simp [Position.target, empty]

theorem child_size (g : Graph) (m : i ∈ s.target) :
    (child g s i).rest.length + 1 = s.rest.length := by
  simpa [child] using (List.perm_cons_erase (target_sub m)).length_eq.symm

theorem Reach.valid (r : Reach g s) : s.Valid g := by
  induction r with
  | root => exact .refl _
  | @step s i _ m ih =>
    have step := ((List.perm_cons_erase (target_sub m)).append_left s.chosen).symm.trans ih
    simpa only [Position.Valid, numbering, child, List.append_assoc, List.singleton_append] using step

theorem Reach.inside (r : Reach g s) (m : i ∈ s.rest) : i < g.n :=
  (numbering.mem r.valid).mp (List.mem_append.mpr (.inr m))

theorem Reach.distinct (r : Reach g s) : s.target.Nodup :=
  (List.nodup_append.mp (numbering.nd r.valid)).2.1.filter _

theorem Reach.terminal (r : Reach g s) (end' : s.rest = []) : numbering g s.chosen := by
  simpa only [Position.Valid, end', List.append_nil] using r.valid

theorem Leaf.numbered (e : Leaf g s l k) (r : Reach g s) : numbering g l := by
  induction e with
  | done stop => exact r.terminal stop
  | step m _ ih => exact ih (r.step m)

theorem Leaf.chosen (e : Leaf g s l k) : s.chosen <+: l := by
  induction e with
  | done => exact List.prefix_refl _
  | step _ _ ih => exact (List.prefix_append _ _).trans ih

theorem Leaf.unique_child (a : Leaf g (child g s i) l k) (b : Leaf g (child g s j) l k) :
    i = j := by
  have x := List.prefix_iff_eq_take.mp a.chosen
  have y := List.prefix_iff_eq_take.mp b.chosen
  simp only [child, List.length_append, List.length_singleton] at x y
  exact List.singleton_inj.mp (List.append_cancel_left (x.trans y.symm))

theorem refine_extends (g : Graph) (n : Nat) (a : Colours) :
    a.trace <+: (refine g n a).trace := by
  induction n generalizing a with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    simp only [refine]
    split
    · exact List.prefix_append _ _
    · exact (List.prefix_append _ _).trans (ih ⟨ranked g a.names,
        a.trace ++ [changes g a.names (ranked g a.names)]⟩)

theorem child_extends (g : Graph) (s : Position) (i : Nat) :
    s.colours.trace <+: (child g s i).colours.trace := by
  simp only [child]
  split
  · exact List.prefix_refl _
  · exact refine_extends _ _ (pin g s.colours i)

theorem Leaf.shape (e : Leaf g s l k) :
    ∃ tr, s.colours.trace <+: tr ∧ k = tr :: code g l := by
  induction e with
  | done => exact ⟨_, List.prefix_refl _, rfl⟩
  | step _ _ ih =>
    obtain ⟨tr, le, eq⟩ := ih
    exact ⟨tr, (child_extends _ _ _).trans le, eq⟩

structure Related (g : Graph) (p : Nat → Nat) (s t : Position) : Prop where
  chosen : s.chosen.map p = t.chosen
  rest : (s.rest.map p).Perm t.rest
  names : Colours.Match g p s.colours t.colours

theorem related_start (cg : g.Closed) (f : Iso g h p) : Related g p (start g) (start h) := by
  refine ⟨rfl, f.perm, ?_⟩
  simp only [start, ← f.size]
  apply refine_map cg f
  refine ⟨rfl, fun i hi => ?_⟩
  have hj := f.inside hi
  simp only [Graph.n] at hi hj
  simpa [Graph.colour, act, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hj]
    using f.colours i hi

private theorem min_perm {a b : Word} (perm : a.Perm b) : a.min? = b.min? := by
  cases eq : a.min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp eq
    rw [empty] at perm
    simp_all
  | some x =>
    obtain ⟨hx, le⟩ := List.min?_eq_some_iff.mp eq
    exact (List.min?_eq_some_iff.mpr ⟨perm.subset hx, fun v m => le v (perm.symm.subset m)⟩).symm

theorem Related.targets (e : Related g p s t) (r : Reach g s) :
    (s.target.map p).Perm t.target := by
  have names : (s.rest.map (act s.colours.names)).Perm (t.rest.map (act t.colours.names)) := by
    apply List.Perm.trans _ (e.rest.map _)
    rw [List.map_map]
    exact .of_eq (List.map_inj_left.mpr fun _ m => e.names.2 _ (r.inside m))
  simp only [Position.target, min_perm names]
  apply List.Perm.trans _ (e.rest.filter _)
  rw [List.filter_map]
  apply List.Perm.of_eq
  congr 1
  exact List.filter_congr fun v hv => by rw [Function.comp_apply, e.names.2 _ (r.inside hv)]

theorem Related.child (cg : g.Closed) (f : Iso g h p) (e : Related g p s t)
    (r : Reach g s) (m : i ∈ s.target) :
    Related g p (child g s i) (child h t (p i)) := by
  have into := (e.targets r).subset (List.mem_map_of_mem m)
  have length : s.target.length = t.target.length := by simpa using (e.targets r).length_eq
  refine ⟨by simp [Coverage.child, e.chosen], ?_, ?_⟩
  · have a := (List.perm_cons_erase (target_sub m)).map p
    have b := List.perm_cons_erase (target_sub into)
    rw [List.map_cons] at a
    exact (a.symm.trans (e.rest.trans b)).cons_inv
  · simp only [Coverage.child, length, ← f.size]
    split
    · exact e.names
    · exact refine_map cg f (pin_map f e.names (r.inside (target_sub m))) _

/-- Fixing the chosen prefix already preserves the whole position. -/
theorem Reach.fixed (cg : g.Closed) (f : Iso g g p) (r : Reach g s)
    (fixed : s.chosen.map p = s.chosen) : Related g p s s := by
  induction r with
  | root => exact related_start cg f
  | @step s i r m ih =>
    simp only [child, List.map_append, List.map_singleton] at fixed
    obtain ⟨same, last⟩ := List.append_inj fixed (List.length_map _)
    have next := (ih same).child cg f r m
    rwa [List.singleton_inj.mp last] at next

/-- Every leaf moves to a genuine leaf with the same entire key. -/
theorem Leaf.map (cg : g.Closed) (f : Iso g h p) (e : Leaf g s l k)
    (r : Reach g s) (same : Related g p s t) : Leaf h t (l.map p) k := by
  induction e generalizing t with
  | @done s end' =>
    have done : t.rest = [] := by simpa [end'] using same.rest.symm
    rw [key, same.names.1, code_map cg (r.terminal end') f, same.chosen]
    exact .done done
  | step m _ ih =>
    exact .step ((same.targets r).subset (List.mem_map_of_mem m))
      (ih (r.step m) (same.child cg f r m))

theorem Leaf.transport (cg : g.Closed) (f : Iso g h p) (e : Leaf g (start g) l k) :
    Leaf h (start h) (l.map p) k := e.map cg f .root (related_start cg f)

end Canon.Sparse.Coverage
