import Canon.SparseCoverage.Exact

/-!
# Finite minima and enough generators for a compressed proof

At a split only the least child keys need to be compared. Along a winning
path it suffices to have one map per depth and possible image of the next
vertex. This gives a quadratic bound on the number of submitted generators
without listing an entire automorphism group.
-/

namespace Canon.Sparse.Coverage
open Count

variable {g : Graph} {s : Position} {l : Word} {k : List Word}

def Least (g : Graph) (s : Position) (l : Word) (k : List Word) :=
  Leaf g s l k ∧ ∀ x y, Leaf g s x y → k ≤ y

private theorem least_child (xs : Word) (nonempty : xs ≠ [])
    (childMin : ∀ i ∈ xs, ∃ l k, Least g (child g s i) l k) :
    ∃ i ∈ xs, ∃ l k, Leaf g (child g s i) l k ∧
      ∀ j ∈ xs, ∀ x y, Leaf g (child g s j) x y → k ≤ y := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    obtain ⟨l, k, first, lower⟩ := childMin i (.head _)
    by_cases empty : xs = []
    · subst xs
      exact ⟨i, by simp, l, k, first, by simpa using lower⟩
    obtain ⟨j, hj, t, z, next, rest⟩ := ih empty (fun v hv => childMin v (.tail _ hv))
    rcases List.le_total k z with le | le
    · refine ⟨i, .head _, l, k, first, ?_⟩
      exact List.forall_mem_cons.mpr ⟨lower,
        fun v hv x y e => List.le_trans le (rest v hv x y e)⟩
    · refine ⟨j, .tail _ hj, t, z, next, ?_⟩
      exact List.forall_mem_cons.mpr ⟨fun x y e => List.le_trans le (lower x y e), rest⟩

theorem least_exists (g : Graph) (s : Position) : ∃ l k, Least g s l k := by
  suffices ∀ fuel, s.rest.length < fuel → ∃ l k, Least g s l k from
    this (s.rest.length + 1) (by omega)
  intro fuel
  induction fuel generalizing s with
  | zero => intro h; omega
  | succ fuel ih =>
    intro len
    by_cases empty : s.target = []
    · have stop := target_empty.mp empty
      refine ⟨_, _, .done stop, fun _ _ e => ?_⟩
      rw [((done_iff stop).mp e).2]
      exact List.le_refl _
    · have children (i : Nat) (m : i ∈ s.target) : ∃ l k, Least g (child g s i) l k :=
        ih _ (by have := child_size g m; omega)
      obtain ⟨i, m, l, k, leaf, lower⟩ := least_child s.target empty children
      refine ⟨l, k, .step m leaf, fun x y e => ?_⟩
      obtain ⟨j, hj, sub⟩ := (split_iff empty).mp e
      exact lower j hj x y sub

def display (g : Graph) (l : Word) : Graph :=
  ⟨(l.map g.colour).toArray,
    (l.map fun i => ((g.row i).map (act (positions l))).mergeSort).toArray⟩

theorem display_iso (a : numbering g l) : Iso g (display g l) (act (positions l)) := by
  have n : (display g l).n = g.n := by simp [display, Graph.n, a.len]
  refine ⟨?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [n]
    exact (a.symm.map _).trans (.of_eq a.read)
  · have m := List.idxOf_lt_length_iff.mpr (a.mem.mpr hi)
    simp [Graph.colour, display, a.index hi, List.getElem?_eq_getElem m, List.getElem_idxOf m]
  · have m := List.idxOf_lt_length_iff.mpr (a.mem.mpr hi)
    simp only [Graph.row, display, a.index hi, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem m, List.getElem_idxOf m, Option.map_some, Option.getD_some]
    exact (List.mergeSort_perm _ _).symm

private theorem witnesses {α β : Type} (R : α → β → Prop) (xs : List α) :
    ∃ ys : List β, ys.length ≤ xs.length ∧
      (∀ y ∈ ys, ∃ x ∈ xs, R x y) ∧
      ∀ x ∈ xs, (∃ y, R x y) → ∃ y ∈ ys, R x y := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, len, ok, all⟩ := ih
    have old : ∀ y ∈ ys, ∃ i ∈ x :: xs, R i y := by
      intro y hy
      obtain ⟨i, hi, h⟩ := ok y hy
      exact ⟨i, .tail _ hi, h⟩
    by_cases found : ∃ y, R x y
    · obtain ⟨y, hy⟩ := found
      refine ⟨y :: ys, Nat.succ_le_succ len,
        List.forall_mem_cons.mpr ⟨⟨x, .head _, hy⟩, old⟩, ?_⟩
      refine List.forall_mem_cons.mpr ⟨fun _ => ⟨y, .head _, hy⟩, ?_⟩
      intro i hi exists'
      obtain ⟨j, hj, t⟩ := all i hi exists'
      exact ⟨j, .tail _ hj, t⟩
    · exact ⟨ys, Nat.le_succ_of_le len, old,
        List.forall_mem_cons.mpr ⟨fun h => False.elim (found h), all⟩⟩

private def pairs (n : Nat) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

private theorem pairs_size (n : Nat) : (pairs n).length = n * n := by
  suffices ∀ xs : List Nat,
      (xs.flatMap fun i => (List.range n).map fun j => (i, j)).length = n * xs.length by
    simpa [pairs] using this (List.range n)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- At each prefix of the winner, all tied children can be copied directly
from the winning child using one of these maps. -/
def Sufficient (g : Graph) (l : Word) (gs : List Gen) :=
  ∀ (xs : Word) (u v : Nat) (r : Word), xs ++ [u] <+: l → xs ++ [v] <+: r →
    numbering g r → code g l = code g r →
    ∃ a ∈ gs, xs.map (act a) = xs ∧ act a u = v

private def Link (g : Graph) (l : Word) (e : Nat × Nat) (a : Gen) :=
  a.size = g.n ∧ Iso g g (act a) ∧ ∀ (xs : Word) (u : Nat), xs.length = e.1 →
    xs ++ [u] <+: l → xs.map (act a) = xs ∧ act a u = e.2

private theorem link_exists (cg : g.Closed) (a : numbering g l) {xs r : Word} {u v : Nat}
    (first : xs ++ [u] <+: l) (next : xs ++ [v] <+: r)
    (b : numbering g r) (same : code g l = code g r) :
    ∃ t, Link g l (xs.length, v) t := by
  obtain ⟨p, f, send⟩ := code_iso cg a b same
  have iso : Iso g g (act (table g.n p)) :=
    f.congr cg (fun _ hi => (act_table hi).symm)
  refine ⟨table g.n p, by simp [table], iso, ?_⟩
  intro ys w len pre
  have moved := pre.map (act (table g.n p))
  rw [a.unpull, send, List.map_append, List.map_singleton] at moved
  have hit := List.prefix_iff_eq_take.mp moved
  have eq := List.prefix_iff_eq_take.mp next
  change ys.length = xs.length at len
  simp only [List.length_append, List.length_map, List.length_singleton, len] at hit
  simp only [List.length_append, List.length_singleton] at eq
  have samePrefix := List.prefix_iff_eq_take.mp pre
  have source := List.prefix_iff_eq_take.mp first
  simp only [List.length_append, List.length_singleton, len] at samePrefix
  simp only [List.length_append, List.length_singleton] at source
  have yz := List.append_inj_left (samePrefix.trans source.symm) len
  obtain ⟨fixed, target⟩ := List.append_inj (hit.trans eq.symm) (by simpa using len)
  exact ⟨fixed.trans yz.symm, List.singleton_inj.mp target⟩

theorem sufficient_exists (cg : g.Closed) (a : numbering g l) :
    ∃ gs : List Gen, gs.length ≤ g.n * g.n ∧ (∀ t ∈ gs, t.size = g.n ∧ Iso g g (act t)) ∧
      Sufficient g l gs := by
  obtain ⟨gs, len, legal, all⟩ := witnesses (Link g l) (pairs g.n)
  refine ⟨gs, by rwa [pairs_size] at len, fun t m => ?_, ?_⟩
  · obtain ⟨_, _, size, iso, _⟩ := legal t m
    exact ⟨size, iso⟩
  · intro xs u v r first next b same
    have depth : xs.length < g.n := by simpa [a.len, Nat.lt_iff_add_one_le] using first.length_le
    have inside : v < g.n := b.mem.mp (next.subset (by simp))
    have index : (xs.length, v) ∈ pairs g.n :=
      List.mem_flatMap.mpr ⟨_, List.mem_range.mpr depth,
        List.mem_map.mpr ⟨_, List.mem_range.mpr inside, rfl⟩⟩
    obtain ⟨t, m, _, _, works⟩ := all _ index (link_exists cg a first next b same)
    exact ⟨t, m, works _ _ rfl first⟩

end Canon.Sparse.Coverage
