import Canon.QEDChords.Circle

/-!
# From a single reported cycle to a spanning circle

With no incoming lines, the fermion table is a permutation. A least
vertex of each orbit is reported by `loopAt`. Consequently a single
report forces *every* vertex onto one circle. The existing canonical
traversal then uses exactly the successor order from photon zero.
-/

namespace Canon.QEDChords

open QEDGraph

variable {g : Graph} {x y v r n i j : Nat}

/-- Port assumptions and the executable single-cycle test, before checking
connectivity, photon count or loop rank. -/
structure Single (g : Graph) : Prop extends Valid g where
  empty : g.incoming = []
  one : (classify g).cycles.length = 1

/-- Prefix of the directed walk, starting at `r`. -/
def tour (g : Graph) (r m : Nat) : List Nat :=
  (List.range m).map fun i => iter g.succ i r

namespace Single

variable (s : Single g)
include s

theorem inside (hv : v < g.size) : g.succ v < g.size := by
  simpa [s.empty] using s.succ_bound hv

theorem stays (hv : v < g.size) (k : Nat) : iter g.succ k v < g.size := by
  induction k with
  | zero => exact hv
  | succ k ih => rw [iter_succ]; exact s.inside ih

private theorem cancel (hx : x < g.size) (hy : y < g.size)
    (e : iter g.succ i x = iter g.succ i y) : x = y := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [iter_succ, iter_succ] at e
    exact ih (s.succ_inj (s.stays hx _) (s.stays hy _) e)

private theorem distinct (hv : v < g.size)
    (first : ∀ i, 0 < i → i < n → iter g.succ i v ≠ v) : (tour g v n).Nodup := by
  rw [tour, List.Nodup, List.pairwise_map]
  refine List.pairwise_lt_range.imp_of_mem fun {i j} _ hj lt e => ?_
  rw [List.mem_range] at hj
  apply first (j - i) (by omega) (by omega)
  apply s.cancel (i := i) (s.stays hv _) hv
  rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  exact e.symm

private theorem period (hv : v < g.size) :
    ∃ m, 0 < m ∧ m ≤ g.size ∧ iter g.succ m v = v ∧
      ∀ i, 0 < i → i < m → iter g.succ i v ≠ v := by
  have some : ∃ m, 0 < m ∧ m ≤ g.size ∧ iter g.succ m v = v := by
    apply Classical.byContradiction
    intro no
    have nd := s.distinct (n := g.size + 1) hv fun i ip hi e => no ⟨i, ip, by omega, e⟩
    have le := nd.length_le_of_subset (l₂ := List.range g.size) (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact List.mem_range.mpr (s.stays hv i))
    simp [tour] at le
    omega
  obtain ⟨m, pos, le, back⟩ := some
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases earlier : ∃ i, 0 < i ∧ i < m ∧ iter g.succ i v = v
    · obtain ⟨i, ip, hi, e⟩ := earlier
      exact ih i hi ip (Nat.le_trans (Nat.le_of_lt hi) le) e
    · exact ⟨m, pos, le, back, fun i ip hi e => earlier ⟨i, ip, hi, e⟩⟩

private theorem reports (hv : v < g.size) (least : Least g.succ v) :
    ∃ m, loopAt g v = some m := by
  obtain ⟨m, pos, le, back, first⟩ := s.period hv
  exact ⟨m, loopAt_iff.mpr ⟨pos, le, back, fun i ip hi =>
    ⟨Nat.lt_of_le_of_ne (least _) (Ne.symm (first i ip hi)), s.stays hv _⟩⟩⟩

/-- Any vertex other than zero has a smaller vertex on its orbit. -/
private theorem smaller (hv : v < g.size) (pos : 0 < v) :
    ∃ i, iter g.succ i v < v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨m, h⟩ := s.reports hv fun i => Nat.le_of_not_lt fun lt => no ⟨i, lt⟩
  obtain ⟨l, zero⟩ := s.reports (v := 0) (by omega) fun _ => Nat.zero_le _
  have one := s.one
  obtain ⟨b, size⟩ : ∃ b, g.size = b+1 := ⟨g.size-1, by omega⟩
  rw [classify, List.length_mergeSort, Graph.cycles, size, List.range_succ_eq_map,
    List.filterMap_cons_some zero, List.length_cons] at one
  have none := List.filterMap_eq_nil_iff.mp
    (List.eq_nil_of_length_eq_zero (Nat.succ.inj one))
  have miss := none v (List.mem_map.mpr ⟨v-1, List.mem_range.mpr (by omega), by omega⟩)
  rw [h] at miss
  contradiction

private theorem to_zero (hv : v < g.size) : ∃ i, iter g.succ i v = 0 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases e : v = 0
    · exact ⟨0, e⟩
    obtain ⟨i, hi⟩ := s.smaller hv (by omega)
    obtain ⟨j, hj⟩ := ih _ hi (s.stays hv _)
    exact ⟨i+j, by rw [iter_add, hj]⟩

private theorem reverse (hv : v < g.size) (i : Nat) :
    ∃ j, iter g.succ j (iter g.succ i v) = v := by
  induction i generalizing v with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨j, hj⟩ := ih (s.inside hv)
    obtain ⟨m, pos, _, back, _⟩ := s.period hv
    cases m with
    | zero => omega
    | succ m => exact ⟨j+m, by rw [iter_add, iter, hj]; exact back⟩

theorem reaches (hx : x < g.size) (hy : y < g.size) : ∃ i, iter g.succ i x = y := by
  obtain ⟨i, hi⟩ := s.to_zero hx
  obtain ⟨j, hj⟩ := s.to_zero hy
  obtain ⟨k, hk⟩ := s.reverse hy j
  exact ⟨i+k, by rw [iter_add, hi, ← hj]; exact hk⟩

/-- No connectivity assumption about the supplied vertex tables is needed. -/
theorem diagram : Diagram g := by
  have pos : 0 < g.size := by
    have one := s.one
    apply Classical.byContradiction
    intro h
    simp [classify, Graph.cycles, show g.size = 0 by omega] at one
  refine ⟨s.toValid, (connected_iff_cut ..).mpr ⟨pos, fun S start closed v hv => ?_⟩⟩
  obtain ⟨i, rfl⟩ := s.reaches pos hv
  clear hv
  induction i with
  | zero => exact start
  | succ i ih =>
    rw [iter_succ]
    have lt := s.stays pos i
    exact (((edges_closed s.paired).mp closed).1 _ lt (s.inside lt)).mp ih

/-- The first return from any root takes exactly `g.size` steps. -/
theorem tour_exact (hr : r < g.size) :
    (tour g r g.size).Perm (List.range g.size) ∧ iter g.succ g.size r = r := by
  obtain ⟨m, pos, _, back, first⟩ := s.period hr
  have short (k : Nat) : ∃ i < m, iter g.succ k r = iter g.succ i r := by
    induction k with
    | zero => exact ⟨0, pos, rfl⟩
    | succ k ih =>
      obtain ⟨i, hi, e⟩ := ih
      have step : iter g.succ (k+1) r = iter g.succ (i+1) r := by
        rw [iter_succ, iter_succ, e]
      by_cases last : i + 1 = m
      · rw [last, back] at step
        exact ⟨0, pos, step⟩
      · exact ⟨i+1, by omega, step⟩
  have all : (tour g r m).Perm (List.range g.size) := by
    refine (List.perm_ext_iff_of_nodup (s.distinct hr first) List.nodup_range).mpr fun v => ?_
    rw [tour, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact s.stays hr _
    · intro hv
      obtain ⟨k, rfl⟩ := s.reaches hr hv
      obtain ⟨i, hi, e⟩ := short k
      exact ⟨i, List.mem_range.mpr hi, e.symm⟩
  have size := all.length_eq
  simp only [tour, List.length_map, List.length_range] at size
  rw [size] at all back
  exact ⟨all, back⟩

private theorem lay_tour (hr : r < g.size) (k i : Nat) (size : i+k = g.size) :
    lay g k (tour g r i) (iter g.succ i r) = tour g r g.size := by
  induction k generalizing i with
  | zero => rw [Nat.add_zero] at size; rw [lay, size]
  | succ k ih =>
    have nd := (s.tour_exact hr).1.nodup_iff.mpr List.nodup_range
    rw [tour, List.Nodup, List.pairwise_map] at nd
    have fresh : iter g.succ i r ∉ tour g r i := by
      intro mem
      obtain ⟨j, hj, e⟩ := List.mem_map.mp mem
      rw [List.mem_range] at hj
      have neq := List.pairwise_iff_getElem.mp nd (i := j) (j := i)
        (by simp; omega) (by simp; omega) hj
      simp only [List.getElem_range] at neq
      exact neq e
    have ext : tour g r (i+1) = tour g r i ++ [iter g.succ i r] := by
      rw [tour, List.range_succ, List.map_append]; rfl
    rw [lay, ite_eq_left ⟨s.stays hr _, fresh⟩, ← ext, ← iter_succ g.succ i r]
    exact ih _ (by omega)

/-- The graph canonicaliser lays the whole line before following any photon. -/
theorem trace_eq (hr : r < g.size) : trace g r = tour g r g.size := by
  let t := tour g r g.size
  have stable (w : Nat) : lay g g.size t w = t := by
    have old : ¬ (w < g.size ∧ w ∉ t) := fun ⟨lt, fresh⟩ =>
      fresh ((s.tour_exact hr).1.mem_iff.mpr (List.mem_range.mpr lt))
    generalize g.size = m
    cases m with
    | zero => rfl
    | succ k => rw [lay, ite_eq_right old]
  have across_old (i : Nat) : across g t i = t := by
    rw [across]; split
    · rfl
    · exact stable _
  have finish (l : List Nat) : l.foldl (across g) t = t := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, across_old, ih]
  have start : lay g g.size [] r = t := s.lay_tour hr _ 0 (Nat.zero_add _)
  rw [trace, s.empty, List.foldl_nil, start]
  exact finish _

omit s in
private theorem tour_port (hi : i < g.size) :
    port (tour g r g.size) i = iter g.succ i r := by
  rw [port, tour, List.getElem?_map, List.getElem?_range hi]; rfl

theorem root (pos : 0 < g.externalPhotons.length) :
    ∃ r < g.size, roots g = [r] ∧ g.mate r = g.size := by
  have label : g.size ∈ g.externalPhotons := s.labels.mem_iff.mpr
    (List.mem_map.mpr ⟨0, List.mem_range.mpr pos, rfl⟩)
  have contact := (List.mem_filter.mp label).1
  rw [photon_eq s.lengths] at contact
  obtain ⟨x, hx, hit⟩ := List.mem_map.mp contact
  rw [roots, s.empty]
  cases e : (List.range g.size).find? fun v => g.mate v == g.size with
  | none => exact absurd (beq_iff_eq.mpr hit) (List.find?_eq_none.mp e x hx)
  | some r =>
    exact ⟨r, List.mem_range.mp (List.mem_of_find?_eq_some e), rfl,
      by simpa using List.find?_some e⟩

theorem boundary (pos : 0 < g.externalPhotons.length) : Boundary g := by
  obtain ⟨r, hr, _, h⟩ := s.root pos
  exact .inr ⟨r, hr, Nat.le_of_eq h.symm⟩

/-- The existing canonical key really is the directed circle with photon
zero at vertex zero. The transporter sends each visited vertex to its
distance along the arrows from that contact. -/
theorem canonical (size : g.size = n+1) (pos : 0 < g.externalPhotons.length) :
    Circle (least g) n ∧ (least g).mate 0 = (least g).size ∧
    ∃ r < g.size, g.mate r = g.size ∧
      ∀ i < g.size, port (result g).image (iter g.succ i r) = i := by
  obtain ⟨r, hr, roots_eq, contact⟩ := s.root pos
  have iso := image_iso s.diagram
  have tied := (mem_ties.mp (ties_head s.diagram).1).1
  rw [roots_eq, List.mem_singleton] at tied
  have image : (result g).image = inverse (tour g r g.size) := by
    change inverse (trace g ((ties g).headD 0)) = _
    rw [tied, s.trace_eq hr]
  have at_i (i : Nat) (hi : i < g.size) : port (result g).image (iter g.succ i r) = i := by
    rw [image, ← tour_port hi, port_inverse_port (s.tour_exact hr).1 hi]
  have zero : port (result g).image r = 0 := at_i 0 (by omega)
  have step (i : Nat) (hi : i < g.size) :
      (least g).succ i = port (result g).image (iter g.succ (i+1) r) := by
    rw [iter_succ, ← iso.next _ (s.stays hr _), at_i i hi]
  refine ⟨⟨iso.size.trans size, by rw [iso.incoming, s.empty, List.map_nil],
    fun i hi => (step i (by omega)).trans (at_i _ (by omega)), ?_⟩, ?_, r, hr, contact, at_i⟩
  · rw [step n (by omega), ← size, (s.tour_exact hr).2, zero]
  · rw [← zero, iso.photon r hr, contact, port_of_le iso.perm (Nat.le_refl _), iso.size]

/-- Classification on the original tables, including the sign. -/
theorem classification (pos : 0 < g.externalPhotons.length) :
    classify g = ⟨[], [], [g.size], (classify g).loops, true, true⟩ := by
  have iso := image_iso s.diagram
  have size := s.diagram.connected.1
  obtain ⟨c, _⟩ := s.canonical (n := g.size-1) (by omega) pos
  rw [← classify_eq s.toValid (iso.diagram s.diagram).toValid iso]
  simp [classify, Graph.outgoing, Graph.paths, c.empty, c.cycles, c.proper, c.negative,
    show g.size - 1 + 1 = g.size by omega]

/-- Agreement with the parity of the full contraction, including the
vertex convention in the graph sign theorem. -/
theorem wick (pos : 0 < g.externalPhotons.length) :
    (odd (contraction g) ^^ oddNumber g.size) = true := by
  rw [← negative_eq_contraction s.toValid]
  exact congrArg Class.negative (s.classification pos)

theorem order (pos : 0 < g.externalPhotons.length) :
    (result g).order = 1 ∧ (symmetries g).length = 1 := by
  have ok : canonicalise g = some (result g) := by
    rw [canonicalise, (diagram_iff _).mpr s.diagram]; rfl
  have one := boundary_order ok (s.boundary pos)
  exact ⟨one, (order_exact ok).2.1.trans one⟩

/-- A transporter is unique even between independently numbered tables. -/
theorem transport_unique (pos : 0 < g.externalPhotons.length) {h : Graph} {σ τ : List Nat}
    (a : Iso σ g h) (b : Iso τ g h) : σ = τ := by
  obtain ⟨r, hr, _, contact⟩ := s.root pos
  have d := (a.diagram s.diagram).toValid
  refine a.rigid s.diagram d b hr (d.mate_inj (a.size ▸ (port_lt a.perm).mpr hr)
    (b.size ▸ (port_lt b.perm).mpr hr) ?_)
  rw [a.photon _ hr, b.photon _ hr, contact, port_of_le a.perm (Nat.le_refl _),
    port_of_le b.perm (Nat.le_refl _)]

end Single
end Canon.QEDChords
