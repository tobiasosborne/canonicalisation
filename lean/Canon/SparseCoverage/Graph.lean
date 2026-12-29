import Std

/-!
# Coloured adjacency lists

Maps are pushforwards on the finite vertex set. The semantics ignore the
order in each adjacency list, but retain multiplicities. Closure suffices
for composition with inverse maps. The membership formulation needs
distinct neighbours as well.
-/

namespace Canon.Sparse.Coverage

structure Graph where
  colours : Array Nat
  rows : Array (List Nat)
  deriving Repr, DecidableEq

def Graph.n (g : Graph) := g.colours.size

def Graph.colour (g : Graph) (i : Nat) := g.colours[i]?.getD 0

def Graph.row (g : Graph) (i : Nat) := g.rows[i]?.getD []

def Graph.Closed (g : Graph) := ∀ i, i < g.n → ∀ j ∈ g.row i, j < g.n

def Graph.Distinct (g : Graph) := ∀ i, i < g.n → (g.row i).Nodup

structure Iso (g h : Graph) (p : Nat → Nat) : Prop where
  perm : ((List.range g.n).map p).Perm (List.range h.n)
  colours : ∀ i, i < g.n → g.colour i = h.colour (p i)
  rows : ∀ i, i < g.n → ((g.row i).map p).Perm (h.row (p i))

variable {g h k : Graph} {p q : Nat → Nat} {i j : Nat}

theorem Iso.refl (g : Graph) : Iso g g id :=
  ⟨by simp, fun _ _ => rfl, fun _ _ => by simp⟩

theorem Iso.size (a : Iso g h p) : g.n = h.n := by simpa using a.perm.length_eq

theorem Iso.inside (a : Iso g h p) (hi : i < g.n) : p i < h.n :=
  List.mem_range.mp (a.perm.subset (List.mem_map_of_mem (List.mem_range.mpr hi)))

theorem Iso.onto (a : Iso g h p) (hj : j < h.n) : ∃ i < g.n, p i = j := by
  simpa only [List.mem_map, List.mem_range] using
    a.perm.symm.subset (List.mem_range.mpr hj)

theorem Iso.trans (a : Iso g h p) (b : Iso h k q) : Iso g k (q ∘ p) := by
  refine ⟨?_, fun i hi => (a.colours i hi).trans (b.colours _ (a.inside hi)), fun i hi => ?_⟩
  · simpa only [List.map_map] using (a.perm.map q).trans b.perm
  · simpa only [List.map_map, Function.comp_apply] using ((a.rows i hi).map q).trans (b.rows _ (a.inside hi))

/-- The inverse on the vertex set. Values outside it are irrelevant. -/
def back (g : Graph) (p : Nat → Nat) (v : Nat) :=
  ((List.range g.n).map p).idxOf v

private theorem back_left (perm : ((List.range g.n).map p).Perm (List.range h.n))
    (hi : i < g.n) : back g p (p i) = i := by
  have eq := (perm.nodup_iff.mpr List.nodup_range).idxOf_getElem i (by simpa using hi)
  rw [List.getElem_map, List.getElem_range] at eq
  exact eq

theorem Iso.left (a : Iso g h p) (hi : i < g.n) : back g p (p i) = i :=
  back_left a.perm hi

theorem Iso.right (a : Iso g h p) (hj : j < h.n) : p (back g p j) = j := by
  obtain ⟨u, hu, rfl⟩ := a.onto hj
  rw [a.left hu]

theorem Iso.inj (a : Iso g h p) (hi : i < g.n) (hj : j < g.n) (e : p i = p j) :
    i = j := by rw [← a.left hi, e, a.left hj]

theorem Iso.symm (a : Iso g h p) (closed : g.Closed) : Iso h g (back g p) := by
  have cancel (l : List Nat) (sub : ∀ i ∈ l, i < g.n) :
      (l.map p).map (back g p) = l := by
    rw [List.map_map]
    exact (List.map_inj_left.mpr fun i hi => a.left (sub i hi)).trans (List.map_id _)
  refine ⟨(a.perm.symm.map _).trans (.of_eq (cancel _ fun _ => List.mem_range.mp)),
    fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := a.onto hj
    rw [a.left hu, a.colours u hu]
  · obtain ⟨u, hu, rfl⟩ := a.onto hj
    rw [a.left hu]
    exact ((a.rows u hu).symm.map _).trans (.of_eq (cancel _ (closed u hu)))

theorem Iso.edges (a : Iso g h p) (closed : g.Closed) (hi : i < g.n) (hj : j < g.n) :
    j ∈ g.row i ↔ p j ∈ h.row (p i) := by
  rw [← (a.rows i hi).mem_iff]
  constructor
  · exact fun m => List.mem_map_of_mem m
  · intro m
    obtain ⟨v, hv, e⟩ := List.mem_map.mp m
    exact a.inj (closed i hi v hv) hj e ▸ hv

/-- On graphs without repeated neighbours, the usual relational definition
is sufficient. No symmetry or loop restriction is required here. -/
theorem iso_iff_edges (cg : g.Closed) (ch : h.Closed) (dg : g.Distinct) (dh : h.Distinct) :
    Iso g h p ↔ ((List.range g.n).map p).Perm (List.range h.n) ∧
      (∀ i, i < g.n → g.colour i = h.colour (p i)) ∧
      ∀ i j, i < g.n → j < g.n → (j ∈ g.row i ↔ p j ∈ h.row (p i)) := by
  constructor
  · exact fun a => ⟨a.perm, a.colours, fun _ _ hi hj => a.edges cg hi hj⟩
  rintro ⟨perm, colours, edges⟩
  have inside {i} (hi : i < g.n) : p i < h.n :=
    List.mem_range.mp (perm.subset (List.mem_map_of_mem (List.mem_range.mpr hi)))
  have left {i} (hi : i < g.n) : back g p (p i) = i := back_left perm hi
  refine ⟨perm, colours, fun i hi => ?_⟩
  apply (List.perm_ext_iff_of_nodup ?_ (dh _ (inside hi))).mpr
  · intro v
    constructor
    · intro m
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp m
      exact (edges _ _ hi (cg i hi j hj)).mp hj
    · intro m
      have pre := perm.symm.subset (List.mem_range.mpr (ch _ (inside hi) v m))
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp pre
      exact List.mem_map_of_mem ((edges _ _ hi (List.mem_range.mp hj)).mpr m)
  · rw [List.Nodup, List.pairwise_map]
    refine (dg i hi).imp_of_mem fun {u v} hu hv ne e => ne ?_
    rw [← left (cg i hi u hu), e, left (cg i hi v hv)]

end Canon.Sparse.Coverage
