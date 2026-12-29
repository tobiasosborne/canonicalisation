import Canon.QuarticCheck.Atlas

/-!
# The matrix of a row determines its diagram

List the slots of a vertex that start an edge to a given vertex. Two matchings
with the same edge counts have lists of the same length. Match the lists in
order and carry the far ends along. This relabels one matching into the other
without moving a vertex.
-/

namespace Canon.QuarticCheck

open CycleSymmetry (Size)
open Matching

variable {n : Nat}

/-- Places at `v` whose slot is the smaller end of an edge to `w`. -/
def starts (M : Matching n) (v w : Fin n) : List (Fin 4) :=
  (List.finRange 4).filter fun i =>
    vertex (M (slot v i)) == w && (slot v i).val < (M (slot v i)).val

theorem mem_starts {M : Matching n} {v w : Fin n} {i : Fin 4} :
    i ∈ starts M v w ↔ vertex (M (slot v i)) = w ∧ (slot v i).val < (M (slot v i)).val := by
  simp [starts]

private theorem count4_eq (p : Fin 4 → Bool) : ((List.finRange 4).filter p).length = count4 p := by
  rw [show List.finRange 4 = [0, 1, 2, 3] from rfl, count4]
  cases h0 : p 0 <;> cases h1 : p 1 <;> cases h2 : p 2 <;> cases h3 : p 3 <;>
    simp [h0, h1, h2, h3]

/-- For ordered vertices the starting slots are counted by the matrix entry. -/
theorem starts_length (M : Matching n) {v w : Fin n} (h : v.val ≤ w.val) :
    (starts M v w).length = joins M v w := by
  rw [starts, count4_eq, joins]
  split
  · rename_i e
    rw [e]
  · rename_i ne
    congr 1
    funext i
    by_cases e : vertex (M (slot v i)) = w
    · have lt : (slot v i).val < (M (slot v i)).val := by
        have h1 := congrArg Fin.val e
        have h2 : v.val ≠ w.val := fun h => ne (Fin.ext h)
        have h3 : (vertex (slot v i)).val = v.val := by rw [vertex_slot]
        simp only [vertex] at h1 h3
        omega
      simp [e, lt]
    · simp [e]

/-- Equal matrices have equal entries. -/
theorem joins_of_triangle {M N : Matching n} (h : triangle M = triangle N) {v w : Fin n}
    (le : v.val ≤ w.val) : joins M v w = joins N v w := by
  have mem : (v, w) ∈ pairs n := by
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨v, w, by simpa using le, rfl⟩
  exact List.map_inj_left.mp h _ mem

section Lift

variable {M N : Matching n}

/-- The slot of `N` in the same position as a starting slot of `M`. -/
def first (M N : Matching n) (s : Slot n) : Slot n :=
  let v := vertex s
  let w := vertex (M s)
  slot v ((starts N v w)[(starts M v w).idxOf (place s)]?.getD 0)

/-- Match starting slots in order, and send their partners to the partners. -/
def lift (M N : Matching n) (s : Slot n) : Slot n :=
  if s.val < (M s).val then first M N s else N (first M N (M s))

private theorem vertex_le {s t : Slot n} (h : s.val < t.val) : (vertex s).val ≤ (vertex t).val := by
  simp only [vertex]
  omega

private theorem first_spec (h : triangle M = triangle N) {s : Slot n} (lt : s.val < (M s).val) :
    vertex (first M N s) = vertex s ∧ vertex (N (first M N s)) = vertex (M s) ∧
      (first M N s).val < (N (first M N s)).val ∧ first N M (first M N s) = s := by
  have le := vertex_le lt
  have len : (starts M (vertex s) (vertex (M s))).length =
      (starts N (vertex s) (vertex (M s))).length := by
    rw [starts_length M le, starts_length N le, joins_of_triangle h le]
  have mem : place s ∈ starts M (vertex s) (vertex (M s)) := by
    rw [mem_starts, slot_eta]
    exact ⟨rfl, lt⟩
  have at1 := List.idxOf_lt_length_iff.mpr mem
  have at2 := at1
  rw [len] at at2
  have value : first M N s = slot (vertex s)
      ((starts N (vertex s) (vertex (M s)))[(starts M (vertex s) (vertex (M s))).idxOf
        (place s)]'at2) := by
    rw [first]
    dsimp only
    rw [List.getElem?_eq_getElem at2]
    rfl
  have mem2 := List.getElem_mem at2
  have spec := mem_starts.mp mem2
  rw [← value] at spec
  have hv : vertex (first M N s) = vertex s := by rw [value, vertex_slot]
  refine ⟨hv, spec.1, spec.2, ?_⟩
  have nd : (starts N (vertex s) (vertex (M s))).Nodup := (List.nodup_finRange 4).filter _
  have hp : place (first M N s) = (starts N (vertex s) (vertex (M s)))[(starts M (vertex s)
      (vertex (M s))).idxOf (place s)]'at2 := by rw [value, place_slot]
  rw [first]
  dsimp only
  rw [hv, spec.1, hp, nd.idxOf_getElem _ at2, List.getElem?_eq_getElem at1]
  change slot (vertex s) ((starts M (vertex s) (vertex (M s)))[_]'at1) = s
  rw [List.getElem_idxOf at1, slot_eta]

private theorem far_start (M : Matching n) {s : Slot n} (h : ¬ s.val < (M s).val) :
    (M s).val < (M (M s)).val := by
  have ne : (M s).val ≠ s.val := fun e => M.ne s (Fin.ext e)
  rw [M.invol]
  omega

private theorem lift_lift (h : triangle M = triangle N) (s : Slot n) :
    lift N M (lift M N s) = s := by
  by_cases lt : s.val < (M s).val
  · have spec := first_spec h lt
    rw [show lift M N s = first M N s by rw [lift, ite_eq_left lt], lift, ite_eq_left spec.2.2.1]
    exact spec.2.2.2
  · have spec := first_spec h (far_start M lt)
    rw [show lift M N s = N (first M N (M s)) by rw [lift, ite_eq_right lt], lift, N.invol,
      ite_eq_right (by have := spec.2.2.1; omega), spec.2.2.2, M.invol]

private theorem lift_vertex (h : triangle M = triangle N) (s : Slot n) :
    vertex (lift M N s) = vertex s := by
  by_cases lt : s.val < (M s).val
  · rw [lift, ite_eq_left lt]
    exact (first_spec h lt).1
  · rw [lift, ite_eq_right lt, (first_spec h (far_start M lt)).2.1, M.invol]

private theorem lift_maps (s : Slot n) :
    N (lift M N s) = lift M N (M s) := by
  by_cases lt : s.val < (M s).val
  · rw [lift, ite_eq_left lt, lift, M.invol, ite_eq_right (by omega)]
  · rw [lift, ite_eq_right lt, lift, ite_eq_left (far_start M lt), N.invol]

/-- Matchings with the same edge counts differ by a move fixing every vertex. -/
theorem same_of_triangle (h : triangle M = triangle N) :
    ∃ g : Move n, Maps g M N ∧ ∀ v, g.on v = v := by
  let g : Move n :=
    { push := tab (lift M N)
      pull := tab (lift N M)
      pull_push := fun s => by rw [tab_apply, tab_apply, lift_lift h]
      push_pull := fun s => by rw [tab_apply, tab_apply, lift_lift h.symm]
      push_block := fun s => by
        rw [tab_apply, tab_apply, lift_vertex h, lift_vertex h, vertex_slot]
      pull_block := fun s => by
        rw [tab_apply, tab_apply, lift_vertex h.symm, lift_vertex h.symm, vertex_slot] }
  have value (s : Slot n) : g s = lift M N s := tab_apply _ s
  refine ⟨g, fun s => by rw [value, value, lift_maps], fun v => ?_⟩
  rw [Move.on, value, lift_vertex h, vertex_slot]

end Lift

/-! ## Every wiring of a row -/

/-- Equivalent matchings have symmetry groups of the same size. -/
theorem Same.size {M N : Matching n} (s : Same M N) {k : Nat} (h : Size (Aut M) k) :
    Size (Aut N) k := by
  obtain ⟨g, hg⟩ := s
  refine CycleSymmetry.Size.via ?_ h
  exact
    { toFun a := ⟨g.inv.mul (a.val.mul g), hg.inv.mul (a.property.mul hg)⟩
      inv a := ⟨g.mul (a.val.mul g.inv), hg.mul (a.property.mul hg.inv)⟩
      left a := Subtype.ext (Move.ext fun s => by simp)
      right a := Subtype.ext (Move.ext fun s => by simp) }

open Lean.Grind in
/-- Equivalent matchings have spaces of invariants of the same dimension. -/
theorem Same.dim {F : Type} [Field F] {M N : Matching n} (s : Same M N) {d : Nat}
    (h : HasDim (Curvature (F := F) M) d) : HasDim (Curvature (F := F) N) d := by
  obtain ⟨g, hg⟩ := s
  have cancel (x : Fin n → Fin 3) : g.carry (g.inv.carry x) = x := by
    rw [← Move.carry_mul, show g.mul g.inv = Move.one n from Move.ext fun s => by simp,
      Move.carry_one]
  have across {M N : Matching n} {g : Move n} (hg : Maps g M N) {f : (Fin n → Fin 3) → F}
      (hf : Curvature N f) : Curvature M fun x => f (g.carry x) := by
    refine ⟨hf.bianchi.carry g, fun a x => ?_⟩
    have := hf.symm ⟨g.mul (a.val.mul g.inv), hg.mul (a.property.mul hg.inv)⟩ (g.carry x)
    rw [Move.carry_mul, Move.carry_mul, Move.carry_inv] at this
    exact this
  obtain ⟨b, hb, coord⟩ := h
  refine ⟨fun i x => b i (g.inv.carry x), fun i => across hg.inv (hb i), fun f hf => ?_⟩
  obtain ⟨a, ha, unique⟩ := coord _ (across hg hf)
  refine ⟨a, fun x => ?_, fun a' ha' => unique a' fun x => ?_⟩
  · have := ha (g.inv.carry x)
    rw [cancel] at this
    exact this
  · have := ha' (g.carry x)
    simp only [comb, Move.carry_inv] at this
    exact this

/-- The numbers of a correct row hold for every matching with its edge counts. -/
theorem Row.Describes.every {row : Row} {M N : Matching n} (h : row.Describes M)
    (e : row.edges = triangle N) : row.Describes N := by
  obtain ⟨g, hg, _⟩ := same_of_triangle (h.edges.symm.trans e)
  exact ⟨h.degree, e, Same.size ⟨g, hg⟩ h.order, Same.dim ⟨g, hg⟩ h.dim⟩

/-- Up to relabelling, every matching has the edge counts of exactly one row. -/
theorem Atlas.graph {rows : List Row} {M : Fin rows.length → Matching n} (h : Atlas n rows M)
    (N : Matching n) : ∃ i : Fin rows.length, (∃ g, rows[i].edges = triangle (act g N)) ∧
      ∀ j : Fin rows.length, (∃ g, rows[j].edges = triangle (act g N)) → j = i := by
  obtain ⟨i, ⟨g, hg⟩, unique⟩ := h.unique N
  refine ⟨i, ⟨g.inv, ?_⟩, fun j ⟨a, ha⟩ => unique j ?_⟩
  · rw [maps_iff.mp hg.inv]
    exact (h.row i).edges
  · obtain ⟨b, hb, _⟩ := same_of_triangle ((h.row j).edges.symm.trans ha)
    exact Same.trans ⟨b, hb⟩ (Same.symm ⟨a, maps_act a N⟩)

end Canon.QuarticCheck
