import Std

/-!
# Cubic diagrams with rigid ports

A vertex has one fermion arriving, one fermion leaving and one photon. The
tables hold internal vertices below `size` and external labels from `size`
on, exactly as in the Rust `Graph`. An isomorphism is a list of images, so
that two automorphisms are the same iff the lists agree.

`Iso.rigid` says that an isomorphism of a connected diagram is determined by
the image of one vertex. `full` turns a nonempty set of vertices closed under
the two outgoing ports into the set of all vertices.
-/

namespace Canon.QEDGraph

structure Graph where
  incoming : List Nat
  next : List Nat
  photon : List Nat
  deriving DecidableEq, Repr

namespace Graph

def size (g : Graph) : Nat := g.next.length

/-- End of the fermion leaving `v`. The default is used only outside the diagram. -/
def succ (g : Graph) (v : Nat) : Nat := g.next[v]?.getD v

/-- Other end of the photon at `v`. -/
def mate (g : Graph) (v : Nat) : Nat := g.photon[v]?.getD v

def externalPhotons (g : Graph) : List Nat := g.photon.filter fun w => decide (g.size ≤ w)

end Graph

/-- The port conditions. Connectivity is separate. -/
structure Valid (g : Graph) : Prop where
  lengths : g.photon.length = g.size
  starts : ∀ v ∈ g.incoming, v < g.size
  fermions : (g.incoming ++ g.next).Perm (List.range (g.size + g.incoming.length))
  paired : ∀ v < g.size, g.mate v < g.size → g.mate v ≠ v ∧ g.mate (g.mate v) = v
  labels : g.externalPhotons.Perm
    ((List.range g.externalPhotons.length).map (g.size + ·))

def valid (g : Graph) : Bool :=
  decide (g.photon.length = g.size) &&
  g.incoming.all (fun v => decide (v < g.size)) &&
  decide ((g.incoming ++ g.next).Perm (List.range (g.size + g.incoming.length))) &&
  (List.range g.size).all (fun v => decide
    (g.mate v < g.size → g.mate v ≠ v ∧ g.mate (g.mate v) = v)) &&
  decide (g.externalPhotons.Perm
    ((List.range g.externalPhotons.length).map (g.size + ·)))

theorem valid_iff (g : Graph) : valid g = true ↔ Valid g := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨fun ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ => ⟨a, b, c, d, e⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩⟩

variable {g h k : Graph} {n v w x y : Nat} {s t σ τ : List Nat}

theorem succ_of_lt (hv : v < g.size) : g.next[v]? = some (g.succ v) := by
  simp [Graph.succ, List.getElem?_eq_getElem (show v < g.next.length from hv)]

theorem next_eq (g : Graph) : g.next = (List.range g.size).map g.succ := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  by_cases h : i < g.size
  · rw [succ_of_lt h, List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h),
      List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt h)]
    rfl

theorem photon_eq (hl : g.photon.length = g.size) :
    g.photon = (List.range g.size).map g.mate := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  by_cases h : i < g.size
  · have hi : i < g.photon.length := hl ▸ h
    rw [List.getElem?_range h, List.getElem?_eq_getElem hi]
    simp [Graph.mate, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt h)]
    rfl

/-! ## Injectivity of the ports -/

private theorem nodup_map {f : Nat → Nat} {l : List Nat} (h : (l.map f).Nodup)
    (hv : v ∈ l) (hw : w ∈ l) (e : f v = f w) : v = w := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hv with hv | hv <;> rcases List.mem_cons.mp hw with hw | hw
    · exact hv.trans hw.symm
    · exact absurd (List.mem_map.mpr ⟨w, hw, e.symm.trans (congrArg f hv)⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨v, hv, e.trans (congrArg f hw)⟩) h.1
    · exact ih h.2 hv hw

namespace Valid

theorem arrivals (a : Valid g) :
    (g.incoming ++ (List.range g.size).map g.succ).Nodup := by
  rw [← next_eq]
  exact a.fermions.nodup_iff.mpr List.nodup_range

theorem succ_inj (a : Valid g) (hv : v < g.size) (hw : w < g.size)
    (e : g.succ v = g.succ w) : v = w :=
  nodup_map (List.nodup_append.mp a.arrivals).2.1 (List.mem_range.mpr hv)
    (List.mem_range.mpr hw) e

theorem succ_bound (a : Valid g) (hv : v < g.size) :
    g.succ v < g.size + g.incoming.length := by
  have m : g.succ v ∈ g.incoming ++ g.next := by
    rw [next_eq g]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
  exact List.mem_range.mp (a.fermions.mem_iff.mp m)

/-- Distinct vertices end on distinct photon targets. -/
theorem mate_inj (a : Valid g) (hv : v < g.size) (hw : w < g.size)
    (e : g.mate v = g.mate w) : v = w := by
  by_cases hm : g.mate v < g.size
  · rw [← (a.paired v hv hm).2, e, (a.paired w hw (e ▸ hm)).2]
  · have nd : g.externalPhotons.Nodup := by
      rw [a.labels.nodup_iff, List.Nodup, List.pairwise_map]
      exact List.nodup_range.imp fun ne eq => ne (by omega)
    have eq : g.externalPhotons =
        ((List.range g.size).filter fun v => decide (g.size ≤ g.mate v)).map g.mate := by
      unfold Graph.externalPhotons
      conv => lhs; rw [photon_eq a.lengths]
      rw [List.filter_map]
      rfl
    rw [eq] at nd
    have mem {u : Nat} (hu : u < g.size) (h : ¬ g.mate u < g.size) :
        u ∈ (List.range g.size).filter fun v => decide (g.size ≤ g.mate v) := by
      simpa [hu] using h
    exact nodup_map nd (mem hv hm) (mem hw (e ▸ hm)) e

end Valid

/-! ## Connectivity of a list of undirected edges -/

inductive Joined (es : List (Nat × Nat)) : Nat → Nat → Prop
  | refl (v : Nat) : Joined es v v
  | forward {u v w : Nat} : Joined es u v → (v, w) ∈ es → Joined es u w
  | backward {u v w : Nat} : Joined es u v → (w, v) ∈ es → Joined es u w

variable {es : List (Nat × Nat)}

namespace Joined

theorem trans {u : Nat} (a : Joined es u v) (b : Joined es v w) : Joined es u w := by
  induction b with
  | refl => exact a
  | forward _ e ih => exact ih.forward e
  | backward _ e ih => exact ih.backward e

theorem symm (a : Joined es v w) : Joined es w v := by
  induction a with
  | refl => exact .refl _
  | forward _ e ih => exact (Joined.refl _ |>.backward e).trans ih
  | backward _ e ih => exact (Joined.refl _ |>.forward e).trans ih

theorem mono {fs : List (Nat × Nat)} (sub : ∀ e ∈ es, e ∈ fs) (a : Joined es v w) :
    Joined fs v w := by
  induction a with
  | refl => exact .refl _
  | forward _ e ih => exact ih.forward (sub _ e)
  | backward _ e ih => exact ih.backward (sub _ e)

/-- A set that no edge leaves contains the component of each of its members. -/
theorem closed {S : Nat → Prop} (no : ∀ e ∈ es, S e.1 ↔ S e.2) (a : Joined es v w)
    (hv : S v) : S w := by
  induction a with
  | refl => exact hv
  | forward _ e ih => exact (no _ e).mp ih
  | backward _ e ih => exact (no _ e).mpr ih

end Joined

/-- The vertices `0, ..., n-1` form one component. The empty diagram has none. -/
def Connected (n : Nat) (es : List (Nat × Nat)) : Prop :=
  0 < n ∧ ∀ v < n, Joined es 0 v

/-- There is no proper cut without a crossing edge. -/
theorem connected_iff_cut (n : Nat) (es : List (Nat × Nat)) :
    Connected n es ↔ 0 < n ∧ ∀ S : Nat → Prop, S 0 →
      (∀ e ∈ es, S e.1 ↔ S e.2) → ∀ v < n, S v :=
  ⟨fun a => ⟨a.1, fun _ zero no v hv => (a.2 v hv).closed no zero⟩,
    fun a => ⟨a.1, a.2 _ (.refl 0) fun _ h => ⟨fun j => j.forward h, fun j => j.backward h⟩⟩⟩

theorem Connected.all (c : Connected n es) {S : Nat → Prop}
    (no : ∀ e ∈ es, S e.1 ↔ S e.2) (hv : v < n) (some : S v) (hw : w < n) : S w :=
  ((c.2 v hv).symm.trans (c.2 w hw)).closed no some

/-- Add the outer end of an edge that leaves the set until there is none. -/
def flood (es : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, s => s
  | fuel + 1, s =>
    match es.find? fun e => decide (e.1 ∈ s) != decide (e.2 ∈ s) with
    | none => s
    | some e => flood es fuel ((if e.1 ∈ s then e.2 else e.1) :: s)

def connected (n : Nat) (es : List (Nat × Nat)) : Bool :=
  decide (0 < n) && (List.range n).all fun v => decide (v ∈ flood es n [0])

private theorem flood_spec {fuel : Nat} (bound : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (nd : s.Nodup) (sub : s ⊆ List.range n) (joined : ∀ v ∈ s, Joined es 0 v)
    (enough : n < fuel + s.length) :
    s ⊆ flood es fuel s ∧ (∀ v ∈ flood es fuel s, Joined es 0 v) ∧
      ∀ e ∈ es, e.1 ∈ flood es fuel s ↔ e.2 ∈ flood es fuel s := by
  induction fuel generalizing s with
  | zero =>
    have := nd.length_le_of_subset sub
    rw [List.length_range] at this
    omega
  | succ fuel ih =>
    rw [flood]
    split
    · rename_i none
      refine ⟨fun _ h => h, joined, fun e he => ?_⟩
      have := List.find?_eq_none.mp none e he
      simpa using this
    · rename_i e found
      have he := List.mem_of_find?_eq_some found
      have cross := List.find?_some found
      have new : (if e.1 ∈ s then e.2 else e.1) ∉ s ∧
          (if e.1 ∈ s then e.2 else e.1) < n ∧
          Joined es 0 (if e.1 ∈ s then e.2 else e.1) := by
        by_cases a : e.1 ∈ s
        · have b : e.2 ∉ s := by simpa [a] using cross
          simpa [a, b] using ⟨(bound e he).2, (joined _ a).forward he⟩
        · have b : e.2 ∈ s := by simpa [a] using cross
          simpa [a] using ⟨(bound e he).1, (joined _ b).backward he⟩
      obtain ⟨sub', rest⟩ := ih (List.nodup_cons.mpr ⟨new.1, nd⟩)
        (List.cons_subset.mpr ⟨List.mem_range.mpr new.2.1, sub⟩)
        (List.forall_mem_cons.mpr ⟨new.2.2, joined⟩) (by rw [List.length_cons]; omega)
      exact ⟨fun _ h => sub' (List.mem_cons_of_mem _ h), rest⟩

theorem connected_iff (bound : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    connected n es = true ↔ Connected n es := by
  simp only [connected, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine and_congr_right fun pos => ?_
  obtain ⟨root, sound, no⟩ := flood_spec (s := [0]) (fuel := n) bound (by simp)
    (by simpa using pos) (by simpa using Joined.refl 0) (by simp)
  have zero := root (List.mem_singleton.mpr rfl)
  exact ⟨fun a v hv => sound v (a v hv), fun a v hv => (a v hv).closed no zero⟩

/-- Internal propagators, each listed once. Parallel propagators are repeated. -/
def Graph.edges (g : Graph) : List (Nat × Nat) :=
  ((List.range g.size).filter fun v => decide (g.succ v < g.size)).map
      (fun v => (min v (g.succ v), max v (g.succ v))) ++
  ((List.range g.size).filter fun v => decide (v < g.mate v ∧ g.mate v < g.size)).map
      (fun v => (v, g.mate v))

theorem edges_bound (g : Graph) : ∀ e ∈ g.edges, e.1 < g.size ∧ e.2 < g.size := by
  intro e he
  simp only [Graph.edges, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at he
  rcases he with ⟨v, ⟨a, b⟩, rfl⟩ | ⟨v, ⟨a, b⟩, rfl⟩ <;> dsimp only <;> omega

/-- Closure under the two outgoing ports is what the edges see. -/
theorem edges_closed
    (paired : ∀ v < g.size, g.mate v < g.size → g.mate v ≠ v ∧ g.mate (g.mate v) = v)
    {S : Nat → Prop} :
    (∀ e ∈ g.edges, S e.1 ↔ S e.2) ↔
      (∀ v < g.size, g.succ v < g.size → (S v ↔ S (g.succ v))) ∧
      (∀ v < g.size, g.mate v < g.size → (S v ↔ S (g.mate v))) := by
  constructor
  · intro no
    constructor
    · intro v hv hs
      have m := no (min v (g.succ v), max v (g.succ v)) (by
        simp only [Graph.edges, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact .inl ⟨v, ⟨hv, hs⟩, rfl⟩)
      rcases Nat.le_total v (g.succ v) with le | le
      · simpa [Nat.min_eq_left le, Nat.max_eq_right le] using m
      · simpa [Nat.min_eq_right le, Nat.max_eq_left le] using m.symm
    · have up (v : Nat) (hv : v < g.size) (hm : g.mate v < g.size) (lt : v < g.mate v) :
          S v ↔ S (g.mate v) := no (v, g.mate v) (by
        simp only [Graph.edges, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        exact .inr ⟨v, ⟨hv, lt, hm⟩, rfl⟩)
      intro v hv hm
      obtain ⟨ne, back⟩ := paired v hv hm
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · have := up (g.mate v) hm (back.symm ▸ hv) (back.symm ▸ lt)
        rw [back] at this
        exact this.symm
      · exact up v hv hm lt
  · rintro ⟨f, p⟩ e he
    simp only [Graph.edges, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at he
    rcases he with ⟨v, ⟨hv, hs⟩, rfl⟩ | ⟨v, ⟨hv, _, hm⟩, rfl⟩
    · rcases Nat.le_total v (g.succ v) with le | le
      · simpa [Nat.min_eq_left le, Nat.max_eq_right le] using f v hv hs
      · simpa [Nat.min_eq_right le, Nat.max_eq_left le] using (f v hv hs).symm
    · exact p v hv hm

/-- The domain of the canonicaliser, with its test. -/
structure Diagram (g : Graph) : Prop extends Valid g where
  connected : Connected g.size g.edges

def diagram (g : Graph) : Bool := valid g && connected g.size g.edges

theorem diagram_iff (g : Graph) : diagram g = true ↔ Diagram g := by
  rw [diagram, Bool.and_eq_true, valid_iff, connected_iff (edges_bound g)]
  exact ⟨fun a => ⟨a.1, a.2⟩, fun a => ⟨a.toValid, a.connected⟩⟩

instance (g : Graph) : Decidable (Diagram g) := decidable_of_iff _ (diagram_iff g)

/-- An arrow is determined by its head and a photon by either end. Reaching
each line start therefore reaches every line completely. -/
theorem full (a : Diagram g) (nd : s.Nodup) (sub : s ⊆ List.range g.size)
    (starts : g.incoming ⊆ s) (nonempty : s ≠ [])
    (next : ∀ v ∈ s, g.succ v < g.size → g.succ v ∈ s)
    (photon : ∀ v ∈ s, g.mate v < g.size → g.mate v ∈ s) :
    s.Perm (List.range g.size) := by
  have lt {v : Nat} (h : v ∈ s) : v < g.size := List.mem_range.mp (sub h)
  -- The targets of the incoming lines and of `s` fill `s` and all outgoing labels.
  let targets := g.incoming ++ s.map g.succ
  let room := s ++ (List.range g.incoming.length).map (g.size + ·)
  have split := List.nodup_append.mp a.arrivals
  have ndt : targets.Nodup := by
    refine List.nodup_append.mpr ⟨split.1, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact nd.imp_of_mem fun hv hw ne e => ne (a.succ_inj (lt hv) (lt hw) e)
    · intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      exact split.2.2 x hx _ (List.mem_map.mpr ⟨v, sub hv, rfl⟩)
  have inside : targets ⊆ room := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (starts hx)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      by_cases h : g.succ v < g.size
      · exact List.mem_append_left _ (next v hv h)
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨g.succ v - g.size, ?_, by omega⟩)
        have := a.succ_bound (lt hv)
        rw [List.mem_range]
        omega
  have filled : room ⊆ targets := by
    intro x hx
    apply Classical.byContradiction
    intro out
    have ndr : room.length ≤ targets.length := by simp [room, targets, Nat.add_comm]
    have := (List.nodup_cons.mpr ⟨out, ndt⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨hx, inside⟩)
    rw [List.length_cons] at this
    omega
  have back (v : Nat) (hv : v < g.size) (h : g.succ v ∈ s) : v ∈ s := by
    rcases List.mem_append.mp (filled (List.mem_append_left _ h)) with m | m
    · exact absurd rfl (split.2.2 _ m _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩))
    · obtain ⟨u, hu, e⟩ := List.mem_map.mp m
      exact a.succ_inj (lt hu) hv e ▸ hu
  obtain ⟨root, hr⟩ := List.exists_mem_of_ne_nil s nonempty
  have closed := (edges_closed a.paired (S := (· ∈ s))).mpr
    ⟨fun v hv h => ⟨fun m => next v m h, back v hv⟩, fun v hv h =>
      ⟨fun m => photon v m h, fun m => by
        have e := (a.paired v hv h).2
        exact e ▸ photon _ m (e.symm ▸ hv)⟩⟩
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun v => ⟨fun h => sub h, fun h => ?_⟩
  exact a.connected.all closed (lt hr) hr (List.mem_range.mp h)

/-! ## Renumberings and isomorphisms -/

/-- Internal vertices move. External labels are fixed. -/
def port (σ : List Nat) (x : Nat) : Nat := σ[x]?.getD x

theorem port_lt (p : σ.Perm (List.range n)) : port σ x < n ↔ x < n := by
  have len : σ.length = n := p.length_eq.trans List.length_range
  unfold port
  by_cases h : x < σ.length
  · rw [List.getElem?_eq_getElem h]
    exact iff_of_true (List.mem_range.mp (p.subset (List.getElem_mem h))) (len ▸ h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    rfl

theorem port_of_le (p : σ.Perm (List.range n)) (h : n ≤ x) : port σ x = x := by
  have len : σ.length = n := p.length_eq.trans List.length_range
  rw [port, List.getElem?_eq_none (len ▸ h)]
  rfl

theorem port_inj (p : σ.Perm (List.range n)) (e : port σ x = port σ y) : x = y := by
  have len : σ.length = n := p.length_eq.trans List.length_range
  have both : x < n ↔ y < n := by rw [← port_lt p, e, port_lt p]
  by_cases h : x < n
  · have hy := both.mp h
    simp only [port, List.getElem?_eq_getElem (len ▸ h : x < σ.length),
      List.getElem?_eq_getElem (len ▸ hy : y < σ.length), Option.getD_some] at e
    exact (List.Nodup.getElem_inj (p.nodup_iff.mpr List.nodup_range)).mp e
  · rwa [port_of_le p (Nat.le_of_not_lt h),
      port_of_le p (Nat.le_of_not_lt (fun hy => h (both.mpr hy)))] at e

theorem map_port (len : σ.length = n) : (List.range n).map (port σ) = σ := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map]
  by_cases h : i < n
  · rw [List.getElem?_range h, List.getElem?_eq_getElem (len ▸ h)]
    simp [port, List.getElem?_eq_getElem (len ▸ h : i < σ.length)]
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega),
      List.getElem?_eq_none (by omega)]
    rfl

/-- `σ` sends vertex `v` of `g` to vertex `σ[v]` of `h`. -/
structure Iso (σ : List Nat) (g h : Graph) : Prop where
  perm : σ.Perm (List.range g.size)
  size : h.size = g.size
  photons : h.photon.length = g.photon.length
  incoming : h.incoming = g.incoming.map (port σ)
  next : ∀ v < g.size, h.succ (port σ v) = port σ (g.succ v)
  photon : ∀ v < g.size, h.mate (port σ v) = port σ (g.mate v)

def isIso (σ : List Nat) (g h : Graph) : Bool :=
  decide (σ.Perm (List.range g.size)) && decide (h.size = g.size) &&
  decide (h.photon.length = g.photon.length) &&
  decide (h.incoming = g.incoming.map (port σ)) &&
  (List.range g.size).all (fun v => h.succ (port σ v) == port σ (g.succ v)) &&
  (List.range g.size).all (fun v => h.mate (port σ v) == port σ (g.mate v))

theorem isIso_iff : isIso σ g h = true ↔ Iso σ g h := by
  simp only [isIso, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩⟩

def Same (g h : Graph) : Prop := ∃ σ, Iso σ g h

/-- First `σ`, then `τ`. -/
def compose (σ τ : List Nat) : List Nat := σ.map (port τ)

def inverse (σ : List Nat) : List Nat := (List.range σ.length).map σ.idxOf

theorem port_compose (hs : σ.Perm (List.range n)) (ht : τ.Perm (List.range n)) (x : Nat) :
    port (compose σ τ) x = port τ (port σ x) := by
  have len : σ.length = n := hs.length_eq.trans List.length_range
  by_cases h : x < σ.length
  · simp [port, compose, List.getElem?_eq_getElem h]
  · have le : n ≤ x := by omega
    rw [port_of_le hs le, port_of_le ht le, port, compose,
      List.getElem?_eq_none (by rw [List.length_map]; omega)]
    rfl

theorem compose_perm (hs : σ.Perm (List.range n)) (ht : τ.Perm (List.range n)) :
    (compose σ τ).Perm (List.range n) := by
  have m := hs.map (port τ)
  rw [map_port (ht.length_eq.trans List.length_range)] at m
  exact m.trans ht

theorem port_inverse (p : σ.Perm (List.range n)) (hx : x < n) :
    port (inverse σ) x = σ.idxOf x ∧ σ.idxOf x < n ∧ port σ (σ.idxOf x) = x := by
  have len : σ.length = n := p.length_eq.trans List.length_range
  have mem : x ∈ σ := p.mem_iff.mpr (List.mem_range.mpr hx)
  have lt := List.idxOf_lt_length_iff.mpr mem
  refine ⟨?_, len ▸ lt, ?_⟩
  · rw [port, inverse, List.getElem?_map, List.getElem?_range (len ▸ hx)]
    rfl
  · rw [port, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]
    rfl

theorem port_inverse_port (p : σ.Perm (List.range n)) (hx : x < n) :
    port (inverse σ) (port σ x) = x := by
  have lt := (port_lt p).mpr hx
  obtain ⟨a, _, c⟩ := port_inverse p lt
  rw [a]
  exact port_inj p c

theorem inverse_perm (p : σ.Perm (List.range n)) : (inverse σ).Perm (List.range n) := by
  have len : σ.length = n := p.length_eq.trans List.length_range
  have nd : (inverse σ).Nodup := by
    rw [inverse, List.Nodup, List.pairwise_map]
    refine List.nodup_range.imp_of_mem fun hx hy ne e => ne ?_
    rw [len, List.mem_range] at hx hy
    rw [← (port_inverse p hx).2.2, e, (port_inverse p hy).2.2]
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun x => ?_
  rw [inverse, len, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact List.mem_range.mpr (port_inverse p (List.mem_range.mp hy)).2.1
  · intro hx
    have hx := List.mem_range.mp hx
    have lt := (port_lt p).mpr hx
    exact ⟨port σ x, List.mem_range.mpr lt, port_inj p (port_inverse p lt).2.2⟩

theorem list_eq (hs : σ.length = n) (ht : τ.length = n)
    (e : ∀ x < n, port σ x = port τ x) : σ = τ := by
  rw [← map_port hs, ← map_port ht]
  exact List.map_congr_left fun x hx => e x (List.mem_range.mp hx)

namespace Iso

theorem length (f : Iso σ g h) : σ.length = g.size := f.perm.length_eq.trans List.length_range

theorem refl (g : Graph) : Iso (List.range g.size) g g := by
  have id (x : Nat) : port (List.range g.size) x = x := by
    by_cases h : x < g.size
    · rw [port, List.getElem?_range h]; rfl
    · exact port_of_le (.refl _) (Nat.le_of_not_lt h)
  refine ⟨.refl _, rfl, rfl, ?_, ?_, ?_⟩
  · exact (List.map_id _).symm.trans (List.map_congr_left fun x _ => (id x).symm)
  · intro v _; rw [id, id]
  · intro v _; rw [id, id]

theorem trans (f : Iso σ g h) (e : Iso τ h k) : Iso (compose σ τ) g k := by
  have q : τ.Perm (List.range g.size) := f.size ▸ e.perm
  have c := port_compose f.perm q
  refine ⟨compose_perm f.perm q, e.size.trans f.size, e.photons.trans f.photons, ?_, ?_, ?_⟩
  · rw [e.incoming, f.incoming, List.map_map]
    exact List.map_congr_left fun x _ => (c x).symm
  · intro v hv
    rw [c, c, e.next _ (f.size ▸ (port_lt f.perm).mpr hv), f.next v hv]
  · intro v hv
    rw [c, c, e.photon _ (f.size ▸ (port_lt f.perm).mpr hv), f.photon v hv]

private theorem cancel (p : σ.Perm (List.range n)) (x : Nat) :
    port (inverse σ) (port σ x) = x := by
  by_cases hx : x < n
  · exact port_inverse_port p hx
  · have le := Nat.le_of_not_lt hx
    rw [port_of_le p le, port_of_le (inverse_perm p) le]

theorem symm (f : Iso σ g h) : Iso (inverse σ) h g := by
  have c := cancel f.perm
  refine ⟨f.size ▸ inverse_perm f.perm, f.size.symm, f.photons.symm, ?_, ?_, ?_⟩
  · rw [f.incoming, List.map_map]
    exact (List.map_id _).symm.trans (List.map_congr_left fun x _ => (c x).symm)
  all_goals
    intro w hw
    rw [f.size] at hw
    obtain ⟨a, b, d⟩ := port_inverse f.perm hw
    rw [a]
    conv => rhs; rw [← d]
  · rw [f.next _ b, c]
  · rw [f.photon _ b, c]

/-- Tables on the same vertices are equal if the isomorphism is the same list. -/
theorem unique (len : g.photon.length = g.size) (f : Iso σ g h) (e : Iso σ g k) : h = k := by
  have onto {x : Nat} (hx : x < g.size) : ∃ v < g.size, port σ v = x :=
    let ⟨_, b, c⟩ := port_inverse f.perm hx
    ⟨_, b, c⟩
  cases h with | mk hi hn hp =>
  cases k with | mk ki kn kp =>
  have a : hi = ki := f.incoming.trans e.incoming.symm
  have b : hn = kn := by
    refine (next_eq ⟨hi, hn, hp⟩).trans (.trans ?_ (next_eq ⟨ki, kn, kp⟩).symm)
    rw [f.size, e.size]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨v, hv, rfl⟩ := onto (List.mem_range.mp hx)
    rw [f.next v hv, e.next v hv]
  have c : hp = kp := by
    refine List.ext_getElem (f.photons.trans e.photons.symm) fun x hx hx' => ?_
    obtain ⟨v, hv, rfl⟩ := onto (len ▸ f.photons ▸ hx : x < g.size)
    have := (f.photon v hv).trans (e.photon v hv).symm
    simpa [Graph.mate, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hx'] using this
  rw [a, b, c]

/-- Being a connected diagram does not depend on the numbering. -/
theorem diagram (a : Diagram g) (f : Iso σ g h) : Diagram h := by
  have bij {m : Nat} (le : g.size ≤ m) : ((List.range m).map (port σ)).Perm (List.range m) := by
    have nd : ((List.range m).map (port σ)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact List.nodup_range.imp fun ne e => ne (port_inj f.perm e)
    refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun w => ?_
    rw [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [List.mem_range] at hv
      by_cases lt : v < g.size
      · exact Nat.lt_of_lt_of_le ((port_lt f.perm).mpr lt) le
      · rwa [port_of_le f.perm (Nat.le_of_not_lt lt)]
    · intro hw
      by_cases lt : w < g.size
      · obtain ⟨_, b, c⟩ := port_inverse f.perm lt
        exact ⟨_, List.mem_range.mpr (Nat.lt_of_lt_of_le b le), c⟩
      · exact ⟨w, List.mem_range.mpr hw, port_of_le f.perm (Nat.le_of_not_lt lt)⟩
  have onto {w : Nat} (hw : w < h.size) : ∃ v < g.size, port σ v = w :=
    let ⟨_, b, c⟩ := port_inverse f.perm (f.size ▸ hw)
    ⟨_, b, c⟩
  have lengths : h.photon.length = h.size := by rw [f.photons, a.lengths, f.size]
  -- Reading a table in the order of the images only permutes it.
  have table {u u' : Nat → Nat} (e : ∀ v < g.size, u' (port σ v) = port σ (u v)) :
      ((List.range h.size).map u').Perm (((List.range g.size).map u).map (port σ)) := by
    rw [f.size]
    refine ((bij (Nat.le_refl _)).map u').symm.trans (.of_eq ?_)
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun v hv => e v (List.mem_range.mp hv)
  have paired : ∀ w < h.size, h.mate w < h.size → h.mate w ≠ w ∧ h.mate (h.mate w) = w := by
    intro w hw hm
    obtain ⟨v, hv, rfl⟩ := onto hw
    rw [f.photon v hv, f.size, port_lt f.perm] at hm
    obtain ⟨ne, back⟩ := a.paired v hv hm
    rw [f.photon v hv, f.photon _ hm, back]
    exact ⟨fun e => ne (port_inj f.perm e), rfl⟩
  refine ⟨⟨lengths, ?_, ?_, paired, ?_⟩, ?_⟩
  · rw [f.incoming, f.size]
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact (port_lt f.perm).mpr (a.starts v hv)
  · have p := table f.next
    rw [← next_eq, ← next_eq] at p
    have q := (List.Perm.refl h.incoming).append p
    conv at q => rhs; rw [f.incoming, ← List.map_append]
    refine q.trans ((a.fermions.map (port σ)).trans ?_)
    rw [f.size, f.incoming, List.length_map]
    exact bij (Nat.le_add_right ..)
  · have p := table f.photon
    rw [← photon_eq lengths, ← photon_eq a.lengths] at p
    have fixed : (g.photon.map (port σ)).filter (fun w => decide (g.size ≤ w)) =
        g.externalPhotons := by
      rw [List.filter_map, Graph.externalPhotons]
      have same : ((fun w => decide (g.size ≤ w)) ∘ port σ) = fun w => decide (g.size ≤ w) := by
        funext w
        have := port_lt f.perm (x := w)
        simp only [Function.comp_apply, decide_eq_decide]
        omega
      rw [same]
      refine (List.map_congr_left (g := id) fun w hw => ?_).trans (List.map_id _)
      exact port_of_le f.perm (by simpa using (List.mem_filter.mp hw).2)
    have e : h.externalPhotons.Perm g.externalPhotons := by
      have := p.filter fun w => decide (g.size ≤ w)
      rw [fixed] at this
      rwa [Graph.externalPhotons, f.size]
    rw [f.size, e.length_eq]
    exact e.trans a.labels
  · refine (connected_iff_cut ..).mpr ⟨f.size ▸ a.connected.1, fun S zero no w hw => ?_⟩
    obtain ⟨z, hz, ez⟩ := onto (f.size ▸ a.connected.1 : 0 < h.size)
    obtain ⟨v, hv, rfl⟩ := onto hw
    have b := (edges_closed paired).mp no
    refine a.connected.all (S := fun v => S (port σ v)) ?_ hz (ez ▸ zero) hv
    refine (edges_closed a.paired (S := fun v => S (port σ v))).mpr
      ⟨fun x hx lt => ?_, fun x hx lt => ?_⟩
    · rw [← f.next x hx]
      exact b.1 _ (f.size ▸ (port_lt f.perm).mpr hx) (by rwa [f.next x hx, f.size, port_lt f.perm])
    · rw [← f.photon x hx]
      exact b.2 _ (f.size ▸ (port_lt f.perm).mpr hx)
        (by rwa [f.photon x hx, f.size, port_lt f.perm])

end Iso

theorem Same.refl (g : Graph) : Same g g := ⟨_, .refl g⟩
theorem Same.symm : Same g h → Same h g := fun ⟨_, f⟩ => ⟨_, f.symm⟩
theorem Same.trans : Same g h → Same h k → Same g k := fun ⟨_, f⟩ ⟨_, e⟩ => ⟨_, f.trans e⟩

/-- Two isomorphisms that agree on one vertex agree everywhere. -/
theorem Iso.rigid (a : Diagram g) (b : Valid h) (f : Iso σ g h) (e : Iso τ g h)
    (hv : v < g.size) (same : port σ v = port τ v) : σ = τ := by
  refine list_eq f.length e.length fun w hw => ?_
  refine a.connected.all (S := fun x => port σ x = port τ x) ?_ hv same hw
  have lt {ρ : List Nat} (q : Iso ρ g h) {x : Nat} (hx : x < g.size) : port ρ x < h.size :=
    q.size ▸ (port_lt q.perm).mpr hx
  refine (edges_closed a.paired (S := fun x => port σ x = port τ x)).mpr
    ⟨fun x hx _ => ?_, fun x hx _ => ?_⟩
  · rw [← f.next x hx, ← e.next x hx]
    exact ⟨congrArg _, b.succ_inj (lt f hx) (lt e hx)⟩
  · rw [← f.photon x hx, ← e.photon x hx]
    exact ⟨congrArg _, b.mate_inj (lt f hx) (lt e hx)⟩

end Canon.QEDGraph
