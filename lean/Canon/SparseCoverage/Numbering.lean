import Canon.SparseCoverage.Graph
import Canon.SparseOrder

/-!
# Numberings and literal graph codes

The search writes the input vertices in output order. The public image is
the inverse, a vertex pushforward. Ranking uses a hash table only for exact
lookups of keys in a sorted list, with the first index at each tie.
-/

namespace Canon.Sparse.Coverage
open Count

variable {α : Type} [BEq α] [Hashable α]

def indices (xs : List α) (start : Nat := 0) : Std.HashMap α Nat :=
  (xs.zipIdx start).foldr (fun z t => t.insert z.1 z.2) ∅

theorem indices_get [LawfulBEq α] {xs : List α} {x : α} (mem : x ∈ xs) (i : Nat) :
    (indices xs i)[x]? = some (i + xs.idxOf x) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons y ys ih =>
    rw [show indices (y :: ys) i = (indices ys (i+1)).insert y i by
      simp only [indices, List.zipIdx_cons, List.foldr_cons]]
    rw [Std.HashMap.getElem?_insert, List.idxOf_cons]
    split
    · simp
    · rename_i ne
      have n : x ≠ y := fun e => ne (beq_iff_eq.mpr e.symm)
      rw [ih ((List.mem_cons.mp mem).resolve_left n)]
      congr 1
      omega

def numbering (g : Graph) (l : Word) := l.Perm (List.range g.n)

def table (n : Nat) (f : Nat → Nat) : Gen := ((List.range n).map f).toArray

theorem act_table {i n : Nat} {f : Nat → Nat} (hi : i < n) :
    act (table n f) i = f i := by
  simp [act, table, List.getElem?_range hi]

theorem whole (a : Gen) : (List.range a.size).map (act a) = a.toList := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
  simp [act, Array.getElem?_eq_getElem (show i < a.size by simpa using hi)]

/-- A table indexing a list by value, restricted to the same finite domain. -/
def positions (l : Word) : Gen :=
  let t := indices l
  table l.length fun v => t[v]?.getD l.length

variable {g h : Graph} {p : Nat → Nat} {l r : Word} {u v : Nat}

theorem numbering.len (a : numbering g l) : l.length = g.n :=
  a.length_eq.trans List.length_range

theorem numbering.mem (a : numbering g l) : v ∈ l ↔ v < g.n :=
  a.mem_iff.trans List.mem_range

theorem numbering.nd (a : numbering g l) : l.Nodup :=
  a.nodup_iff.mpr List.nodup_range

theorem numbering.image (a : numbering g l) (f : Iso g h p) : numbering h (l.map p) :=
  (a.map p).trans f.perm

theorem numbering.index (a : numbering g l) (hv : v < g.n) :
    act (positions l) v = l.idxOf v := by
  simp only [positions, act_table (show v < l.length by rw [a.len]; exact hv),
    indices_get (a.mem.mpr hv), Nat.zero_add, Option.getD_some]

theorem numbering.lookup (a : numbering g l) (hv : v < g.n) :
    act l.toArray (l.idxOf v) = v := by
  have inside := List.idxOf_lt_length_iff.mpr (a.mem.mpr hv)
  simp [act, List.getElem?_eq_getElem inside, List.getElem_idxOf inside]

theorem numbering.read (a : numbering g l) :
    l.map (act (positions l)) = List.range g.n := by
  apply List.ext_getElem (by simp [a.len])
  intro i hi _
  rw [List.getElem_map, List.getElem_range, a.index (a.mem.mp (List.getElem_mem _)),
    a.nd.idxOf_getElem]

theorem numbering.map_left (a : numbering g l) (f : Iso g h p) :
    (l.map p).map (back g p) = l := by
  rw [List.map_map]
  exact (List.map_inj_left.mpr fun _ m => f.left (a.mem.mp m)).trans (List.map_id _)

theorem numbering.index_map (a : numbering g l) (f : Iso g h p) (hv : v < g.n) :
    (l.map p).idxOf (p v) = l.idxOf v := by
  have m := List.idxOf_lt_length_iff.mpr (a.mem.mpr hv)
  have e := (a.image f).nd.idxOf_getElem (l.idxOf v) (by simpa using m)
  rw [List.getElem_map, List.getElem_idxOf m] at e
  exact e

theorem sorted_iff {xs ys : Word} : xs.mergeSort = ys.mergeSort ↔ xs.Perm ys := by
  have a := List.mergeSort_perm xs (fun x y => decide (x ≤ y))
  have b := List.mergeSort_perm ys (fun x y => decide (x ≤ y))
  have sorted (w : Word) : w.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
      (by simp; exact fun _ _ _ => Nat.le_trans) (by simp; exact Nat.le_total) w
  exact ⟨fun eq => a.symm.trans ((List.Perm.of_eq eq).trans b), fun perm =>
    List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      (sorted xs) (sorted ys) (a.trans (perm.trans b.symm))⟩

/-- The colour word followed by every sorted adjacency list. -/
def code (g : Graph) (l : Word) : List Word :=
  let image := positions l
  (l.map g.colour) :: l.map fun i => ((g.row i).map (act image)).mergeSort

theorem code_map (cg : g.Closed) (a : numbering g l) (f : Iso g h p) :
    code g l = code h (l.map p) := by
  simp only [code, List.cons.injEq, List.map_map]
  refine ⟨List.map_inj_left.mpr fun _ m => f.colours _ (a.mem.mp m), ?_⟩
  apply List.map_inj_left.mpr
  intro i hi
  simp only [Function.comp_apply, sorted_iff]
  apply List.Perm.trans _ ((f.rows i (a.mem.mp hi)).map (act (positions (l.map p))))
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_inj_left.mpr
  intro j hj
  have inside := cg i (a.mem.mp hi) j hj
  rw [Function.comp_apply, a.index inside, (a.image f).index (f.inside inside), a.index_map f inside]

/-- Every numbering has a unique position map to any other numbering of
the same size. Equality of literal codes makes it a graph isomorphism. -/
theorem code_iso (ch : h.Closed) (a : numbering g l) (b : numbering h r)
    (eq : code g l = code h r) : ∃ f, Iso g h f ∧ l.map f = r := by
  simp only [code, List.cons.injEq] at eq
  have len : l.length = r.length := by simpa using congrArg List.length eq.1
  let f := act r.toArray ∘ act (positions l)
  have move : l.map f = r := by
    unfold f
    rw [← List.map_map, a.read,
      show g.n = r.toArray.size by simp [← a.len, len], whole]
  have perm : ((List.range g.n).map f).Perm (List.range h.n) :=
    (a.symm.map f).trans ((List.Perm.of_eq move).trans b)
  have point := eq.1
  have rows := eq.2
  rw [← move, List.map_map] at point
  have send (op : Nat → Word) : r.map op = l.map (op ∘ f) := by rw [← List.map_map, move]
  rw [send] at rows
  refine ⟨f, ⟨perm, fun i hi => List.map_inj_left.mp point i (a.mem.mpr hi), fun i hi => ?_⟩,
    move⟩
  have j := List.mem_range.mp (perm.subset (List.mem_map_of_mem (List.mem_range.mpr hi)))
  have e := sorted_iff.mp (List.map_inj_left.mp rows i (a.mem.mpr hi))
  have t := e.map (act r.toArray)
  simp only [List.map_map] at t
  apply t.trans
  apply List.Perm.of_eq
  refine (List.map_inj_left.mpr ?_).trans (List.map_id _)
  intro v hv
  have inside := ch _ j v hv
  rw [Function.comp_apply, b.index inside, b.lookup inside]
  rfl

end Canon.Sparse.Coverage
