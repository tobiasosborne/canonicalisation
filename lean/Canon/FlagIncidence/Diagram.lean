import Canon.SparseCoverage.Graph

/-!
# Numbered incidence graphs

A flag is a slot occurrence, even when its colour is shared with other
slots at the same vertex. An open slot has no mate. The first `k` colours
name vertices, so comparisons use the same colour boundary on both sides.
-/

namespace Canon.FlagIncidence

open Sparse.Coverage

structure Diagram (k n f : Nat) where
  vertexColour : Fin n → Fin k
  flagColour : Fin f → Nat
  owner : Fin f → Fin n
  mate : Fin f → Option (Fin f)
  reciprocal : ∀ i j, mate i = some j → mate j = some i
  distinct : ∀ i, mate i ≠ some i

variable {k n f : Nat}

/-- Every in-range graph index is a vertex or an offset flag. -/
theorem index_cases {i : Nat} (hi : i < n + f) :
    (∃ v : Fin n, i = v.val) ∨ ∃ s : Fin f, i = n + s.val := by
  by_cases h : i < n
  · exact .inl ⟨⟨i, h⟩, rfl⟩
  · exact .inr ⟨⟨i - n, by omega⟩, by simp only; omega⟩

namespace Diagram

variable (D : Diagram k n f)

/-- Prepend each flag to its owner's row, processing later slots first. -/
private def buckets (slots : List (Fin f)) : Array (List Nat) :=
  slots.foldr (fun i a => a.modify (D.owner i).val (fun xs => (n + i.val) :: xs))
    (Array.replicate n [])

private theorem buckets_size (slots : List (Fin f)) : (D.buckets slots).size = n := by
  induction slots with
  | nil => simp [buckets]
  | cons i slots ih => simpa [buckets] using ih

private theorem buckets_get (slots : List (Fin f)) (v : Fin n) :
    (D.buckets slots)[v.val]? =
      some ((slots.filter (fun i => D.owner i == v)).map (fun i => n + i.val)) := by
  induction slots with
  | nil => simp [buckets, v.isLt]
  | cons i slots ih =>
    rw [buckets, List.foldr_cons, Array.getElem?_modify, ← buckets, ih, List.filter_cons]
    by_cases h : D.owner i = v
    · simp [h]
    · simp [h, show (D.owner i).val ≠ v.val from fun e => h (Fin.ext e)]

/-- Vertices first in the declared order, then one vertex per flag.
Each flag row starts with its owner and has at most one other entry. -/
def graph : Graph where
  colours := Array.ofFn (fun v => (D.vertexColour v).val) ++
    Array.ofFn (fun i => k + D.flagColour i)
  rows := D.buckets (List.finRange f) ++ Array.ofFn (fun i =>
    (D.owner i).val :: ((D.mate i).map (fun j => n + j.val)).toList)

@[simp] theorem graph_n : D.graph.n = n + f := by simp [Graph.n, graph]

@[simp] theorem graph_rows : D.graph.rows.size = n + f := by simp [graph, buckets_size]

theorem vertex_lt (v : Fin n) : v.val < D.graph.n := by rw [graph_n]; omega

theorem flag_lt (i : Fin f) : n + i.val < D.graph.n := by rw [graph_n]; omega

@[simp] theorem colour_vertex (v : Fin n) : D.graph.colour v.val = (D.vertexColour v).val := by
  rw [Graph.colour, graph, Array.getElem?_append_left (by simp)]
  simp

@[simp] theorem colour_flag (i : Fin f) : D.graph.colour (n + i.val) = k + D.flagColour i := by
  rw [Graph.colour, graph, Array.getElem?_append_right (by simp)]
  simp

theorem row_vertex (v : Fin n) : D.graph.row v.val =
    ((List.finRange f).filter (fun i => D.owner i == v)).map (fun i => n + i.val) := by
  rw [Graph.row, graph, Array.getElem?_append_left (by simp [buckets_size]), buckets_get]
  rfl

theorem row_flag (i : Fin f) : D.graph.row (n + i.val) =
    (D.owner i).val :: ((D.mate i).map (fun j => n + j.val)).toList := by
  rw [Graph.row, graph, Array.getElem?_append_right (by simp [buckets_size])]
  simp [buckets_size]

/-- The colour threshold recovers the two sorts, even at isolated vertices. -/
theorem colour_lt {x : Nat} (hx : x < D.graph.n) : D.graph.colour x < k ↔ x < n := by
  rw [graph_n] at hx
  rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · simp
  · rw [colour_flag]; omega

@[simp] theorem vertex_vertex (u v : Fin n) : v.val ∉ D.graph.row u.val := by
  rw [row_vertex]
  rintro h
  obtain ⟨i, _, e⟩ := List.mem_map.mp h
  omega

@[simp] theorem vertex_flag (v : Fin n) (i : Fin f) :
    n + i.val ∈ D.graph.row v.val ↔ D.owner i = v := by
  simp [row_vertex, Fin.val_inj]

@[simp] theorem flag_vertex (i : Fin f) (v : Fin n) :
    v.val ∈ D.graph.row (n + i.val) ↔ D.owner i = v := by
  rw [row_flag]
  cases D.mate i with
  | none => simp [Fin.val_inj, eq_comm]
  | some j => simp [Fin.val_inj, eq_comm, show v.val ≠ n + j.val by omega]

@[simp] theorem flag_flag (i j : Fin f) :
    n + j.val ∈ D.graph.row (n + i.val) ↔ D.mate i = some j := by
  rw [row_flag]
  cases D.mate i <;> simp [Fin.val_inj, show n + j.val ≠ (D.owner i).val by omega, eq_comm]

theorem closed : D.graph.Closed := by
  intro x hx y hy
  rw [graph_n] at hx
  rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · rw [row_vertex] at hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact D.flag_lt i
  · rw [row_flag] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact D.vertex_lt _
    · cases e : D.mate i with
      | none => simp [e] at hy
      | some j => simp [e] at hy; exact hy ▸ D.flag_lt j

theorem sorted (x : Nat) (hx : x < D.graph.n) : (D.graph.row x).Pairwise (· < ·) := by
  rw [graph_n] at hx
  rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · rw [row_vertex, List.pairwise_map]
    exact ((List.pairwise_lt_finRange f).filter _).imp (fun h => Nat.add_lt_add_left h n)
  · rw [row_flag]
    cases D.mate i with
    | none => simp
    | some j => simp; omega

theorem nodup : D.graph.Distinct := fun x hx =>
  (D.sorted x hx).imp (fun h => Nat.ne_of_lt h)

theorem loopless (x : Nat) (hx : x < D.graph.n) : x ∉ D.graph.row x := by
  rw [graph_n] at hx
  rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · exact D.vertex_vertex v v
  · exact fun h => D.distinct i ((D.flag_flag i i).mp h)

theorem symmetric (x y : Nat) (hx : x < D.graph.n) (hy : y < D.graph.n) :
    y ∈ D.graph.row x ↔ x ∈ D.graph.row y := by
  rw [graph_n] at hx hy
  rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases index_cases hy with ⟨w, rfl⟩ | ⟨j, rfl⟩ <;> simp
  exact ⟨D.reciprocal i j, D.reciprocal j i⟩

end Diagram
end Canon.FlagIncidence
