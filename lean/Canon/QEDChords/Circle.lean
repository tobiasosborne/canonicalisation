import Canon.QEDGraphBridge
import Canon.QEDGraphCanonical

/-!
# Numbering a directed fermion circle

Vertex zero is followed by 1 through n, then back to zero. Photon data are
arbitrary subject to the existing port conditions. The closing fermion
propagator covers every tree edge, including for two parallel propagators.
-/

namespace Canon.QEDChords

open QEDGraph

variable {g h : Graph} {n i v : Nat}

/-- The arrow order of a circle on `n+1` vertices. -/
structure Circle (g : Graph) (n : Nat) : Prop where
  size : g.size = n + 1
  empty : g.incoming = []
  step : ∀ i < n, g.succ i = i + 1
  close : g.succ n = 0

def ring (n : Nat) (photons : List Nat) : Graph :=
  ⟨[], (List.range n).map Nat.succ ++ [0], photons⟩

theorem ring_circle (n : Nat) (photons : List Nat) : Circle (ring n photons) n := by
  refine ⟨by simp [ring, Graph.size], rfl, fun i hi => ?_, ?_⟩
  · simp only [Graph.succ, ring, List.getElem?_append_left (by simpa using hi :
      i < ((List.range n).map Nat.succ).length), List.getElem?_map, List.getElem?_range hi]
    rfl
  · simp [Graph.succ, ring]

theorem ring_fermions (n : Nat) (photons : List Nat) :
    (ring n photons).next.Perm (List.range (n + 1)) := by
  rw [List.range_succ_eq_map]
  exact List.perm_append_comm (l₂ := [0])

namespace Circle

variable (c : Circle g n)
include c

theorem inside (hi : i < g.size) : g.succ i < g.size := by
  rw [c.size] at hi ⊢
  by_cases e : i = n
  · rw [e, c.close]; omega
  · rw [c.step i (by omega)]; omega

theorem at_zero (hi : i ≤ n) : iter g.succ i 0 = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iter_succ, ih (by omega), c.step i (by omega)]

theorem returns : iter g.succ (n + 1) 0 = 0 := by
  rw [iter_succ, c.at_zero (Nat.le_refl n), c.close]

theorem cycles : g.cycles = [n + 1] := by
  have first : loopAt g 0 = some (n + 1) := by
    refine loopAt_iff.mpr ⟨Nat.succ_pos _, Nat.le_of_eq c.size.symm, c.returns, fun i ip hi => ?_⟩
    rw [c.size, c.at_zero (by omega)]
    exact ⟨ip, hi⟩
  rw [Graph.cycles, c.size, List.range_succ_eq_map, List.filterMap_cons_some first]
  refine congrArg (List.cons _) (List.filterMap_eq_nil_iff.mpr ?_)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hi
  cases h : loopAt g (i+1) with
  | none => rfl
  | some l =>
    have le := ((loopAt_iff.mp h).all (by rw [c.size]; omega) (n-i)).1
    have e : iter g.succ (n-i) (i+1) = 0 := by
      conv => lhs; arg 3; rw [← c.at_zero (i := i+1) (by omega)]
      rw [← iter_add, show i + 1 + (n-i) = n + 1 by omega, c.returns]
    omega

theorem negative : g.negative = true := by
  rw [Graph.negative, Graph.outgoing, c.empty, c.cycles]
  rfl

theorem diagram (a : Valid g) : Diagram g := by
  refine ⟨a, (connected_iff_cut ..).mpr ⟨by rw [c.size]; omega, fun S start closed v hv => ?_⟩⟩
  rw [c.size] at hv
  induction v with
  | zero => exact start
  | succ i ih =>
    have lt : i < g.size := by rw [c.size]; omega
    have step := ((edges_closed a.paired).mp closed).1 i lt (c.inside lt)
    rw [c.step i (by omega)] at step
    exact step.mp (ih (by omega))

theorem edge (hi : i < g.size) :
    g.edges[i]? = some (min i (g.succ i), max i (g.succ i)) := by
  rw [Graph.edges, List.filter_eq_self.mpr (fun _ hx =>
    decide_eq_true (c.inside (List.mem_range.mp hx))),
    List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Even the one-vertex tadpole has positive loop rank. -/
theorem rank_pos : 0 < (classify g).loops := by
  have lt := (List.getElem?_eq_some_iff.mp (c.edge (i := n) (by rw [c.size]; omega))).choose
  change 0 < g.edges.length + 1 - g.size
  rw [c.size]; omega

theorem tree : Tree g.size g.edges (· - 1) (· - 1) id := by
  refine ⟨by rw [c.size]; omega, edges_bound g, fun _ _ _ => by omega,
    fun _ _ _ => by simp only [id_eq]; omega, fun _ _ _ _ h => h, ?_⟩
  intro v hv nv
  have hi : v - 1 < n := by rw [c.size] at hv; omega
  left
  rw [c.edge (by omega), c.step _ hi, show v - 1 + 1 = v by omega,
    Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]

omit c in
private theorem climbs (v m : Nat) (pos : 0 < v) (le : v ≤ m) :
    v ∈ climb (· - 1) id m 0 m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [climb, ite_eq_right (by omega), ite_eq_left (show id 0 < id (m + 1) from Nat.succ_pos _),
      List.mem_cons]
    by_cases h : v = m+1
    · exact .inl h
    · exact .inr (ih (by omega))

/-- The edge returning to zero covers every edge in the forward path. -/
theorem proper : onePI g = true := by
  refine (onePI_iff g).mpr ((irreducible_iff c.tree).mpr fun v hv nz => ?_)
  rw [c.size] at hv
  refine ⟨n, (0, n), ?_, fun u hu nu => ?_, ?_⟩
  · rw [c.edge (by rw [c.size]; omega), c.close, Nat.min_zero, Nat.max_zero]
  · rw [c.size] at hu
    change u - 1 ≠ n
    omega
  · simpa only [id_eq, Nat.zero_add] using climbs v n (by omega) (by omega)

/-- A named photon at zero fixes the entire directed order. -/
theorem unique (a : Valid g) (b : Valid h) (d : Circle h n)
    (root : g.mate 0 = g.size) (root' : h.mate 0 = h.size) (same : Same g h) :
    g = h := by
  obtain ⟨σ, iso⟩ := same
  have fix : σ = List.range g.size := by
    refine list_eq iso.length List.length_range fun v hv => ?_
    conv => rhs; rw [port, List.getElem?_range hv]
    change port σ v = v
    rw [c.size] at hv
    induction v with
    | zero =>
      have lt : 0 < g.size := by rw [c.size]; omega
      apply b.mate_inj (iso.size ▸ (port_lt iso.perm).mpr lt) (iso.size ▸ lt)
      rw [iso.photon _ lt, root, port_of_le iso.perm (Nat.le_refl _), root', iso.size]
    | succ i ih =>
      have lt : i < n := by omega
      rw [← c.step i lt, ← iso.next _ (by rw [c.size]; omega), ih (by omega), d.step i lt, c.step i lt]
  rw [fix] at iso
  exact Iso.unique a.lengths (.refl _) iso

end Circle
end Canon.QEDChords
