import Canon.FlagIncidence.Transport

/-!
# Every graph isomorphism lifts exactly once

Restrict the map and its inverse using the colour ranges. Adjacency of a
flag to a vertex determines its owner. Adjacency to the other flags
determines the whole optional mate, including absence of a match.
-/

namespace Canon.FlagIncidence

open Sparse.Coverage
open CycleSymmetry (Bij Size)

variable {k n f m g : Nat} {D : Diagram k n f} {E : Diagram k m g} {p : Nat → Nat}

namespace Transport

theorem pair (t : Transport D E) (i j : Fin f) :
    D.mate i = some j ↔ E.mate (t.flag i) = some (t.flag j) := by
  rw [t.mate, Option.map_eq_some_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ => t.flag.inj e ▸ h⟩

/-- Only the values of the proposed graph map inside the graph matter. -/
theorem iso_of_agree (t : Transport D E) (h : ∀ i, i < n + f → t.push i = p i) :
    Iso D.graph E.graph p := by
  apply (iso_iff_edges D.closed E.closed D.nodup E.nodup).mpr
  rw [D.graph_n, E.graph_n]
  refine ⟨?_, ?_, ?_⟩
  · have eq : (List.range (n + f)).map t.push = (List.range (n + f)).map p :=
      List.map_inj_left.mpr fun i hi => h i (List.mem_range.mp hi)
    rw [← eq]
    exact t.perm
  · intro x hx
    rw [← h x hx]
    rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
    · simp [t.vertices]
    · simp [t.flags]
  · intro x y hx hy
    rw [← h x hx, ← h y hy]
    rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases index_cases hy with ⟨w, rfl⟩ | ⟨j, rfl⟩ <;> simp
    · rw [t.owner]; exact ⟨congrArg t.vertex.toFun, t.vertex.inj⟩
    · rw [t.owner]; exact ⟨congrArg t.vertex.toFun, t.vertex.inj⟩
    · exact t.pair i j

theorem iso (t : Transport D E) : Iso D.graph E.graph t.push :=
  t.iso_of_agree fun _ _ => rfl

end Transport

section Decode

variable (a : Iso D.graph E.graph p)
include a

private theorem sort_iff {x : Nat} (hx : x < D.graph.n) : p x < m ↔ x < n := by
  rw [← E.colour_lt (a.inside hx), ← a.colours x hx, D.colour_lt hx]

private def readVertex (v : Fin n) : Fin m :=
  ⟨p v.val, (sort_iff a (D.vertex_lt v)).mpr v.isLt⟩

private def readFlag (i : Fin f) : Fin g :=
  ⟨p (n + i.val) - m, by
    have inside := a.inside (D.flag_lt i)
    have := sort_iff a (D.flag_lt i)
    rw [E.graph_n] at inside
    omega⟩

private theorem read_flag (i : Fin f) : m + (readFlag a i).val = p (n + i.val) := by
  have := sort_iff a (D.flag_lt i)
  simp only [readFlag]
  omega

private def vertices : Bij (Fin n) (Fin m) where
  toFun := readVertex a
  inv := readVertex (a.symm D.closed)
  left v := Fin.ext (a.left (D.vertex_lt v))
  right v := Fin.ext (a.right (E.vertex_lt v))

private def flags : Bij (Fin f) (Fin g) where
  toFun := readFlag a
  inv := readFlag (a.symm D.closed)
  left i := by
    apply Fin.ext
    apply Nat.add_left_cancel (n := n)
    rw [read_flag, read_flag, a.left (D.flag_lt i)]
  right i := by
    apply Fin.ext
    apply Nat.add_left_cancel (n := m)
    rw [read_flag, read_flag, a.right (E.flag_lt i)]

private theorem flags_eq (i : Fin f) : m + (flags a i).val = p (n + i.val) := read_flag a i
private theorem vertices_eq (v : Fin n) : (vertices a v).val = p v.val := rfl

/-- Compute both bijections from a verified graph pushforward. -/
def ofIso : Transport D E where
  vertex := vertices a
  flag := flags a
  vertices v := by
    apply Fin.ext
    rw [← D.colour_vertex, ← E.colour_vertex, vertices_eq, a.colours _ (D.vertex_lt v)]
  flags i := by
    have h := a.colours _ (D.flag_lt i)
    rw [← flags_eq a, D.colour_flag, E.colour_flag] at h
    exact Nat.add_left_cancel h
  owner i := by
    rw [← E.flag_vertex, flags_eq, vertices_eq, ← a.edges D.closed (D.flag_lt i) (D.vertex_lt _)]
    exact (D.flag_vertex ..).mpr rfl
  mate i := by
    apply Option.ext
    intro b
    rw [Option.map_eq_some_iff, ← E.flag_flag, flags_eq]
    constructor
    · intro h
      let j := (flags a).inv b
      have e : flags a j = b := (flags a).right _
      have hit : n + j.val ∈ D.graph.row (n + i.val) := by
        rw [a.edges D.closed (D.flag_lt i) (D.flag_lt j), ← flags_eq a j, e]
        exact h
      exact ⟨j, (D.flag_flag i j).mp hit, e⟩
    · rintro ⟨j, h, rfl⟩
      rw [flags_eq, ← a.edges D.closed (D.flag_lt i) (D.flag_lt j)]
      exact (D.flag_flag i j).mpr h

theorem ofIso_push (x : Nat) (hx : x < n + f) : (ofIso a).push x = p x := by
  rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · exact (ofIso a).push_vertex v
  · exact ((ofIso a).push_flag i).trans (flags_eq a i)

end Decode

theorem iso_iff : Iso D.graph E.graph p ↔
    ∃ t : Transport D E, ∀ i, i < n + f → t.push i = p i :=
  ⟨fun a => ⟨ofIso a, ofIso_push a⟩, fun ⟨t, h⟩ => t.iso_of_agree h⟩

/-- Count functions on the finite graph only. Every function here uses
the identity extension, the convention of `Sparse.Count.act`. -/
abbrev GraphMap (D : Diagram k n f) (E : Diagram k m g) :=
  { p : Nat → Nat // Iso D.graph E.graph p ∧ (∀ x, n + f ≤ x → p x = x) }

/-- A bijection of *all* transports, including between distinct diagrams. -/
def isoBij (D : Diagram k n f) (E : Diagram k m g) : Bij (Transport D E) (GraphMap D E) where
  toFun t := ⟨t.push, t.iso, fun _ => t.outside⟩
  inv p := ofIso p.property.1
  left t := Transport.faithful (ofIso_push t.iso)
  right p := by
    apply Subtype.ext
    funext x
    by_cases h : x < n + f
    · exact ofIso_push p.property.1 x h
    · exact ((ofIso p.property.1).outside (Nat.le_of_not_gt h)).trans
        (p.property.2 x (Nat.le_of_not_gt h)).symm

theorem size_iff {s : Nat} : Size (Transport D E) s ↔ Size (GraphMap D E) s :=
  ⟨CycleSymmetry.Size.via (isoBij D E).symm, CycleSymmetry.Size.via (isoBij D E)⟩

end Canon.FlagIncidence
