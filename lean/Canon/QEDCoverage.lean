import Canon.QEDReferences
import Canon.QEDReplay

/-!
# Relating the executable graph reader to the independent orbit count

The count uses bijections of finite types, the reader uses lists of
naturals. Every valid diagram determines a connected contraction, and
equality of their vertex orbits implies isomorphism of the original
tables. This suffices for an upper bound on the number of replay keys.
-/

namespace Canon.QEDCoverage

open QEDGraph QEDBatch QEDReplay
open QEDCounts (Contraction both)
open CycleSymmetry (Bij)

variable {g h : Graph} {n f p L : Nat}

private theorem split_length (l : List Nat) (a b c : Nat → Bool)
    (part : ∀ i ∈ l, (a i).toNat + (b i).toNat + (c i).toNat = 1) :
    (l.filter a).length + (l.filter b).length + (l.filter c).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have step := part i List.mem_cons_self
    have := ih fun j hj => part j (List.mem_cons_of_mem _ hj)
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;>
      simp [ha, hb, hc] at step ⊢ <;> omega

/-- Count each photon pair from both ends, and count fermions by their
target. Positive rank avoids any assumption about truncated subtraction. -/
theorem rank (d : Valid g) (pos : 0 < (classify g).loops) :
    g.size + 2 = 2 * ((classify g).loops + g.incoming.length) + g.externalPhotons.length := by
  let vertices := List.range g.size
  let inside (v : Nat) := decide (v < g.size)
  have incoming : g.incoming.filter inside = g.incoming :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (d.starts i hi)
  have targets : (List.range (g.size + g.incoming.length)).filter inside = vertices := by
    rw [List.range_add, List.filter_append, List.filter_eq_self.mpr
      (show ∀ i ∈ List.range g.size, inside i = true from fun _ hi => decide_eq_true (List.mem_range.mp hi))]
    simp [List.filter_map, Function.comp_def, inside, vertices]
  have count := (d.fermions.filter inside).length_eq
  rw [targets, List.filter_append, incoming, List.length_append, next_eq g, List.filter_map,
    List.length_map, show vertices.length = g.size from List.length_range] at count
  let a (v : Nat) := decide (v < g.mate v ∧ g.mate v < g.size)
  let b (v : Nat) := decide (g.mate v < v)
  let c (v : Nat) := decide (g.size ≤ g.mate v)
  have part := split_length vertices a b c (by
    intro i hi
    have hi' := List.mem_range.mp hi
    have := d.paired i hi'
    simp only [a, b, c]
    by_cases hm : g.mate i < g.size
    · have ne := (this hm).1
      rcases (show i < g.mate i ∨ g.mate i < i by omega) with lt | lt <;>
        simp [hm, lt, Nat.not_le.mpr hm, Nat.not_lt.mpr (Nat.le_of_lt lt)]
    · simp [hm, Nat.le_of_not_lt hm, show ¬ g.mate i < i by omega])
  have same : ((vertices.filter a).map g.mate).Perm (vertices.filter b) := by
    have nd : ((vertices.filter a).map g.mate).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact (List.nodup_range.filter a).imp_of_mem fun hi hj ne eq =>
        ne (d.mate_inj (List.mem_range.mp (List.mem_filter.mp hi).1)
          (List.mem_range.mp (List.mem_filter.mp hj).1) eq)
    refine (List.perm_ext_iff_of_nodup nd (List.nodup_range.filter b)).mpr fun v => ?_
    simp only [vertices, List.mem_map, List.mem_filter, List.mem_range, a, b, decide_eq_true_eq]
    constructor
    · rintro ⟨i, ⟨hi, hlt, hm⟩, rfl⟩
      exact ⟨hm, by rw [(d.paired _ hi hm).2]; exact hlt⟩
    · rintro ⟨hv, hm⟩
      have back := (d.paired v hv (by omega)).2
      exact ⟨g.mate v, ⟨by omega, by rw [back]; exact ⟨hm, hv⟩⟩, back⟩
  have two := same.length_eq
  rw [List.length_map] at two
  have ext : g.externalPhotons.length = (vertices.filter c).length := by
    unfold Graph.externalPhotons
    rw [photon_eq d.lengths, List.filter_map, List.length_map]
    rfl
  have edges : (classify g).loops = (vertices.filter (inside ∘ g.succ)).length +
      (vertices.filter a).length + 1 - g.size := by
    simp only [classify, Graph.edges, List.length_append, List.length_map]
    rfl
  rw [show vertices.length = g.size from List.length_range] at part
  unfold vertices at *
  omega

/-! ## Translating the two kinds of ports -/

private abbrev Port (n k : Nat) := Fin n ⊕ Fin k

private def number {k : Nat} : Port n k → Nat
  | .inl v => v.val
  | .inr i => n + i.val

private theorem number_inj {k : Nat} {x y : Port n k} (h : number x = number y) : x = y := by
  cases x <;> cases y <;> simp [number] at * <;> omega

private theorem number_lt {k : Nat} (x : Port n k) : number x < n + k := by
  cases x <;> simp [number] <;> omega

private theorem numbered {k i : Nat} (hi : i < n + k) : ∃ x : Port n k, number x = i := by
  by_cases hv : i < n
  · exact ⟨.inl ⟨i, hv⟩, rfl⟩
  · exact ⟨.inr ⟨i-n, by omega⟩, by simp only [number]; omega⟩

private structure Shape (g : Graph) (n f p : Nat) : Prop where
  graph : Diagram g
  size : g.size = n
  pairs : g.incoming.length = f
  photons : g.externalPhotons.length = p

private def Specifies (g : Graph) (d : Contraction 0 (Fin n) (Fin f) (Fin f) (Fin p)) : Prop :=
  (∀ i : Fin f, g.incoming[i.val]? = some (number (d.flow.next (.inr i)))) ∧
  (∀ v : Fin n, number (d.flow.next (.inl v)) = g.succ v) ∧
  (∀ v : Fin n, number (d.mate.mate (.inl v)) = g.mate v)

private theorem fermions (s : Shape g n f p) : ∃ u : Bij (Port n f) (Port n f),
    (∀ i : Fin f, g.incoming[i.val]? = some (number (u (.inr i)))) ∧
    (∀ v : Fin n, number (u (.inl v)) = g.succ v) := by
  let l := g.incoming ++ g.next
  have perm : l.Perm (List.range (n+f)) := by rw [← s.size, ← s.pairs]; exact s.graph.fermions
  have len := perm.length_eq.trans List.length_range
  have nodup := perm.nodup_iff.mpr List.nodup_range
  let idx (x : Port n f) := number (Sum.swap x)
  have bound (x : Port n f) : idx x < l.length := by
    rw [len, Nat.add_comm]
    exact number_lt _
  have exists_target (x : Port n f) : ∃ y : Port n f, number y = l[idx x]'(bound x) :=
    numbered (List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem (bound x))))
  let next (x : Port n f) := Classical.choose (exists_target x)
  have spec (x : Port n f) : number (next x) = l[idx x]'(bound x) := Classical.choose_spec (exists_target x)
  have inj (x y : Port n f) (e : next x = next y) : x = y := by
    have eq := nodup.getElem_inj.mp ((spec x).symm.trans ((congrArg number e).trans (spec y)))
    have eq' : x.swap = y.swap := number_inj eq
    simpa using congrArg Sum.swap eq'
  have surj (y : Port n f) : ∃ x, next x = y := by
    obtain ⟨i, hi, hit⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mpr (List.mem_range.mpr (number_lt y)))
    obtain ⟨x, hx⟩ := numbered (n := f) (k := n) (i := i) (by omega)
    have pos : idx x.swap = i := by simpa [idx] using hx
    refine ⟨x.swap, number_inj ((spec _).trans ?_)⟩
    subst pos
    exact hit
  let u : Bij (Port n f) (Port n f) :=
    ⟨next, fun y => Classical.choose (surj y), fun _ => inj _ _ (Classical.choose_spec (surj _)),
      fun _ => Classical.choose_spec (surj _)⟩
  refine ⟨u, fun i => ?_, fun v => ?_⟩
  · have hi : i.val < g.incoming.length := by rw [s.pairs]; exact i.isLt
    have e : number (u (.inr i)) = g.incoming[i.val] := (spec _).trans (List.getElem_append_left hi)
    rw [e, List.getElem?_eq_getElem hi]
  · have hv : v.val < g.size := by rw [s.size]; exact v.isLt
    have j : idx (.inl v) = g.incoming.length + v.val := by rw [s.pairs]; rfl
    have pos : g.incoming.length ≤ idx (.inl v) := by omega
    refine (spec _).trans ((List.getElem_append_right pos).trans ?_)
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, j, Nat.add_sub_cancel_left, succ_of_lt hv]

private theorem photons (s : Shape g n f p) : ∃ t : QuarticCounts.Matching (Port n p),
    QEDCounts.Attached t ∧ ∀ v : Fin n, number (t.mate (.inl v)) = g.mate v := by
  have inside (v : Fin n) : v.val < g.size := s.size.symm ▸ v.isLt
  have mem (v : Fin n) : g.mate v ∈ g.photon := by
    rw [photon_eq s.graph.lengths]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (inside v), rfl⟩
  have out (v : Fin n) : ∃ y : Port n p, number y = g.mate v := by
    apply numbered
    by_cases h : g.mate v < g.size
    · rw [s.size] at h; omega
    · have lab := s.graph.labels.mem_iff.mp
        (List.mem_filter.mpr ⟨mem v, decide_eq_true (Nat.le_of_not_lt h)⟩)
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp lab
      rw [s.size] at eq
      rw [← eq, ← s.photons]
      exact Nat.add_lt_add_left (List.mem_range.mp hi) _
  have ext (i : Fin p) : ∃ v : Fin n, g.mate v = n + i.val := by
    have m : n + i.val ∈ g.externalPhotons :=
      s.graph.labels.mem_iff.mpr (List.mem_map.mpr
        ⟨i.val, List.mem_range.mpr (s.photons.symm ▸ i.isLt), by rw [s.size]⟩)
    have h := (List.mem_filter.mp m).1
    rw [photon_eq s.graph.lengths] at h
    obtain ⟨v, hv, hit⟩ := List.mem_map.mp h
    exact ⟨⟨v, s.size ▸ List.mem_range.mp hv⟩, hit⟩
  let back (i : Fin p) : Fin n := Classical.choose (ext i)
  let mate : Port n p → Port n p := Sum.elim (fun v => Classical.choose (out v))
    (fun i => .inl (back i))
  have spec (v : Fin n) : number (mate (.inl v)) = g.mate v := Classical.choose_spec (out v)
  have contact (i : Fin p) : g.mate (back i) = n + i.val := Classical.choose_spec (ext i)
  have invol : ∀ y, mate (mate y) = y := by
    rintro (v | i)
    · cases e : mate (.inl v) with
      | inl w =>
        have hit : g.mate v = w.val := (spec v).symm.trans (congrArg number e)
        have eq := (s.graph.paired _ (inside v) (hit.symm ▸ inside w)).2
        rw [hit] at eq
        exact number_inj ((spec w).trans eq)
      | inr j =>
        have hit : g.mate v = n + j.val := (spec v).symm.trans (congrArg number e)
        exact congrArg Sum.inl (Fin.ext (s.graph.mate_inj (inside (back j)) (inside v)
          ((contact j).trans hit.symm)))
    · exact number_inj ((spec (back i)).trans (contact i))
  have free : ∀ y, mate y ≠ y := by
    rintro (v | i) he
    · have hit : g.mate v = v.val := (spec v).symm.trans (congrArg number he)
      exact (s.graph.paired _ (inside v) (hit.symm ▸ inside v)).1 hit
    · contradiction
  exact ⟨⟨mate, invol, free⟩, fun _ _ => nofun, spec⟩

private abbrev Model (n f p : Nat) := Contraction 0 (Fin n) (Fin f) (Fin f) (Fin p)

private theorem connected (s : Shape g n f p) {d : Model n f p} (a : Specifies g d) :
    d.Connected := by
  intro cut closed
  let colour (v : Nat) := if h : v < n then cut.vertex ⟨v,h⟩ else false
  let side (v : Nat) := colour v = colour 0
  have vertex (v : Fin n) : colour v = cut.vertex v := dite_eq_left v.isLt
  have constant : ∀ e ∈ g.edges, side e.1 ↔ side e.2 := by
    refine (edges_closed s.graph.paired).mpr ⟨?_, ?_⟩
    · intro v hv h
      rw [s.size] at hv h
      let x : Fin n := ⟨v, hv⟩
      have spec : number (d.flow.next (.inl x)) = g.succ v := a.2.1 x
      have keep := closed.next (.inl x)
      cases e : d.flow.next (.inl x) with
      | inl y =>
        rw [e] at spec keep
        have eq : y.val = g.succ v := spec
        unfold side
        rw [← eq, vertex y, show colour v = cut.vertex x from vertex x]
        exact iff_of_eq (congrArg (· = colour 0) (show cut.vertex y = cut.vertex x from keep).symm)
      | inr i => rw [e] at spec; simp only [number] at spec; omega
    · intro v hv h
      rw [s.size] at hv h
      let x : Fin n := ⟨v, hv⟩
      have spec : number (d.mate.mate (.inl x)) = g.mate v := a.2.2 x
      have keep := closed.mate (.inl x)
      cases e : d.mate.mate (.inl x) with
      | inl y =>
        rw [e] at spec keep
        have eq : y.val = g.mate v := spec
        unfold side
        rw [← eq, vertex y, show colour v = cut.vertex x from vertex x]
        exact iff_of_eq (congrArg (· = colour 0) (show cut.vertex y = cut.vertex x from keep).symm)
      | inr i => rw [e] at spec; simp only [number] at spec; omega
  have atV (v : Fin n) : cut.vertex v = colour 0 :=
    (vertex v).symm.trans ((s.graph.connected.2 v (s.size.symm ▸ v.isLt)).closed constant rfl)
  have atI (i : Fin f) : cut.source i = colour 0 := by
    have keep := closed.next (.inr i)
    cases e : d.flow.next (.inr i) with
    | inl v => rw [e] at keep; exact keep.symm.trans (atV v)
    | inr j =>
      have hit := a.1 i
      rw [e] at hit
      have lt := s.graph.starts _ (List.mem_iff_getElem?.mpr ⟨_, hit⟩)
      rw [s.size, number] at lt
      omega
  refine ⟨colour 0, fun x => ?_⟩
  match x with
  | .inl (.inl v) => exact atV v
  | .inl (.inr i) => exact atI i
  | .inr (.inl o) =>
    have keep := closed.next (d.flow.next.inv (.inr o))
    rw [d.flow.next.right] at keep
    cases e : d.flow.next.inv (.inr o) with
    | inl v => rw [e] at keep; exact keep.trans (atV v)
    | inr i => rw [e] at keep; exact keep.trans (atI i)
  | .inr (.inr j) =>
    have keep := closed.mate (.inr j)
    cases e : d.mate.mate (.inr j) with
    | inl v => rw [e] at keep; exact keep.symm.trans (atV v)
    | inr i => exact absurd e (d.attached _ _)

private abbrev Allowed (n f p : Nat) := {d : Model n f p // d.Allowed .all ∧ d.Connected}

private theorem convert (s : Shape g n f p) : ∃ d : Allowed n f p, Specifies g d.val := by
  obtain ⟨u, src, dst⟩ := fermions s
  obtain ⟨t, ext, mate⟩ := photons s
  let d : Model n f p := ⟨⟨u, fun _ => 0, fun x => by
    cases x <;> simp only [QEDCounts.paint] <;> cases u _ <;> rfl⟩, t, ext⟩
  have spec : Specifies g d := ⟨src, dst, mate⟩
  exact ⟨⟨d, trivial, connected s spec⟩, spec⟩

/-! ## Reflecting equality of vertex orbits -/

private theorem names (u : Bij (Fin n) (Fin n)) :
    ∃ σ : List Nat, σ.Perm (List.range n) ∧ ∀ v : Fin n, port σ v = (u v).val := by
  let rename (v : Nat) := if h : v < n then (u ⟨v,h⟩).val else v
  have act (v : Fin n) : rename v = (u v).val := dite_eq_left v.isLt
  have nd : ((List.range n).map rename).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.nodup_range.imp_of_mem fun {i j} hi hj ne e => ?_
    have h : (u ⟨i,List.mem_range.mp hi⟩).val = (u ⟨j,List.mem_range.mp hj⟩).val :=
      (act ⟨i,List.mem_range.mp hi⟩).symm.trans (e.trans (act ⟨j,List.mem_range.mp hj⟩))
    exact ne (congrArg Fin.val (u.inj (Fin.ext h)))
  refine ⟨(List.range n).map rename, (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr ?_, ?_⟩
  · intro j
    rw [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [show rename i = (u ⟨i,List.mem_range.mp hi⟩).val from act ⟨i,List.mem_range.mp hi⟩]
      exact Fin.isLt _
    · intro hj
      let v : Fin n := ⟨j,hj⟩
      exact ⟨(u.inv v).val, List.mem_range.mpr (Fin.isLt _),
        (act _).trans (congrArg Fin.val (u.right v))⟩
  · intro v
    rw [port, List.getElem?_map, List.getElem?_range v.isLt]
    exact act v

abbrev Orbit (n f p : Nat) := QEDCounts.Diagram .all 0 n f f p

private def orbit (d : Allowed n f p) : Orbit n f p := Quotient.mk _ d

private theorem reflect {d e : Allowed n f p} (s : Shape g n f p) (t : Shape h n f p)
    (a : Specifies g d.val) (b : Specifies h e.val) (eq : orbit d = orbit e) : Same g h := by
  obtain ⟨u, change⟩ := Quotient.exact eq
  have moved : d.val.map u (Bij.refl _) (Bij.refl _) (Bij.refl _) = e.val :=
    congrArg Subtype.val change
  obtain ⟨σ, perm, act⟩ := names u
  have move {k : Nat} (x : Port n k) :
      number (both u (Bij.refl _) x) = port σ (number x) := by
    cases x with
    | inl v => exact (act v).symm
    | inr i => exact (port_of_le perm (Nat.le_add_right n i.val)).symm
  have flow (x : Port n f) : number (e.val.flow.next (both u (Bij.refl _) x)) =
      port σ (number (d.val.flow.next x)) := by
    rw [← moved, ← move]
    exact congrArg number (d.val.flow.map_next u (Bij.refl _) (Bij.refl _) x)
  refine ⟨σ, s.size.symm ▸ perm, t.size.trans s.size.symm,
    t.graph.lengths.trans (t.size.trans (s.size.symm.trans s.graph.lengths.symm)), ?_, ?_, ?_⟩
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    by_cases hi : i < f
    · let j : Fin f := ⟨i, hi⟩
      rw [b.1 j, a.1 j, Option.map_some]
      exact congrArg some (flow (.inr j))
    · rw [List.getElem?_eq_none (by rw [t.pairs]; omega),
        List.getElem?_eq_none (by rw [s.pairs]; omega), Option.map_none]
  · intro v hv
    let x : Fin n := ⟨v, s.size ▸ hv⟩
    rw [show port σ v = (u x).val from act x, ← b.2.1, ← a.2.1 x]
    exact flow (.inl x)
  · intro v hv
    let x : Fin n := ⟨v, s.size ▸ hv⟩
    rw [show port σ v = (u x).val from act x, ← b.2.2, ← a.2.2 x, ← moved, ← move]
    exact congrArg number (d.val.map_mate u (Bij.refl _) (Bij.refl _) (Bij.refl _) (.inl x))

/-! ## From cardinality to coverage -/

private def Represents (q : Orbit n f p) (g : Graph) : Prop :=
  Shape g n f p ∧ ∃ d : Allowed n f p, Specifies g d.val ∧ orbit d = q

open Classical in
private noncomputable def project (q : Orbit n f p) : Graph :=
  if h : ∃ g, Represents q g then least (Classical.choose h) else ⟨[], [], []⟩

private theorem represents (s : Shape g n f p) : ∃ q : Orbit n f p, project q = least g := by
  obtain ⟨d, a⟩ := convert s
  have ex : ∃ h, Represents (orbit d) h := ⟨g, s, d, a, rfl⟩
  obtain ⟨t, e, b, eq⟩ := Classical.choose_spec ex
  exact ⟨orbit d, by
    rw [project, dite_eq_left ex]
    exact (least_eq_iff t.graph s.graph).mpr (reflect t s b a eq)⟩

def connectedRequest (f p L : Nat) : Request := ⟨f, p, L, false, .all⟩

/-- Equality to the independent orbit count suffices. No reference list
of graphs and no adjustment for a presumed vertex stabiliser is needed. -/
theorem exhaustive {rs : List Row} {t : Seen}
    (ok : run (test (connectedRequest f p L)) ∅ rs = some t)
    (pos : 0 < L) (size : n + 2 = 2 * (L + f) + p)
    (count : QuarticCounts.card (Orbit n f p) = (t.size : Int))
    (a : Diagram g) (m : Matches (connectedRequest f p L) g) :
    ∃ r ∈ rs, Same r.input g := by
  obtain ⟨e⟩ := QuarticCounts.card_size.mp count
  let atlas := (List.finRange t.size).map fun i => project (e.inv i)
  have incl (h : Graph) (d : Diagram h) (matched : Matches (connectedRequest f p L) h) :
      least h ∈ atlas := by
    obtain ⟨src, ext, loops, _⟩ := matched
    simp only [connectedRequest] at src ext loops
    have order := rank d.toValid (by omega)
    obtain ⟨q, spec⟩ := represents (g := h) (n := n) (p := p) (f := f)
      ⟨d, by omega, src, ext⟩
    exact List.mem_map.mpr ⟨e q, List.mem_finRange _, by rw [e.left]; exact spec⟩
  have sup (r : Row) (good : Good (test (connectedRequest f p L)) r) : key r ∈ atlas := by
    obtain ⟨c, hc, test⟩ := good
    exact incl _ (canonicalise_eq hc).1 (test_iff.mp test).1
  have covered := covers _ ok atlas sup (by simp [atlas])
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp (covered (incl _ a m))
  obtain ⟨_, d, _⟩ := (accepted ok).1 r hr
  exact ⟨r, hr, (least_eq_iff d a).mp eq⟩

/-- Every connected five-loop Bhabha diagram appears in a successful
replay of length 1,162,266. The independent count is kernel-checked. -/
theorem bhabha_five {rs : List Row} {t : Seen}
    (ok : run (test (connectedRequest 2 0 5)) ∅ rs = some t) (size : t.size = 1162266)
    (a : Diagram g) (m : Matches (connectedRequest 2 0 5) g) :
    ∃ r ∈ rs, Same r.input g := by
  apply exhaustive (n := 12) ok (by decide) (by decide) _ a m
  rw [size]
  exact QEDReferences.bhabha_five

theorem bhabha_six {rs : List Row} {t : Seen}
    (ok : run (test (connectedRequest 2 0 6)) ∅ rs = some t) (size : t.size = 21499754)
    (a : Diagram g) (m : Matches (connectedRequest 2 0 6) g) :
    ∃ r ∈ rs, Same r.input g := by
  apply exhaustive (n := 14) ok (by decide) (by decide) _ a m
  rw [size]
  exact QEDReferences.bhabha_six

theorem annihilation_connected {rs : List Row} {t : Seen}
    (ok : run (test (connectedRequest 1 2 4)) ∅ rs = some t) (size : t.size = 63540)
    (a : Diagram g) (m : Matches (connectedRequest 1 2 4) g) :
    ∃ r ∈ rs, Same r.input g := by
  apply exhaustive (n := 10) ok (by decide) (by decide) _ a m
  rw [size]
  exact QEDReferences.annihilation_connected


/-! ## Auditing a cut against a full traversal -/

def selected (q : Request) (rs : List Row) : List Row :=
  rs.filter fun r => (!q.proper || (classify r.input).onePI) &&
    q.rule.keep (classify r.input).cycles

/-- A second traversal applying the requested cuts can be checked against
the size of the slice in the complete connected traversal. Both streams
can use arbitrary order and unrelated vertex names. -/
theorem filtered {q : Request} {rs ss : List Row} {t u : Seen}
    (all : run (test (connectedRequest q.pairs q.photons q.loops)) ∅ rs = some t)
    (pos : 0 < q.loops) (size : n + 2 = 2 * (q.loops + q.pairs) + q.photons)
    (count : QuarticCounts.card (Orbit n q.pairs q.photons) = (t.size : Int))
    (ok : run (test q) ∅ ss = some u) (len : u.size = (selected q rs).length)
    (a : Diagram g) (m : Matches q g) : ∃ r ∈ ss, Same r.input g := by
  let atlas := (selected q rs).map key
  have incl (h : Graph) (d : Diagram h) (hm : Matches q h) : least h ∈ atlas := by
    obtain ⟨src, ext, loops, proper, cycles⟩ := hm
    obtain ⟨r, hr, σ, iso⟩ := exhaustive all pos size count d
      ⟨src, ext, loops, by simp [connectedRequest], rfl⟩
    obtain ⟨_, dr, _⟩ := (accepted all).1 r hr
    refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩,
      (least_eq_iff dr d).mpr ⟨σ, iso⟩⟩
    rw [← classify_eq dr.toValid d.toValid iso, cycles, Bool.and_true]
    cases e : q.proper
    · rfl
    · exact proper e
  have sup (r : Row) (good : Good (test q) r) : key r ∈ atlas := by
    obtain ⟨c, hc, test⟩ := good
    exact incl _ (canonicalise_eq hc).1 (test_iff.mp test).1
  have covered := covers _ ok atlas sup (by rw [List.length_map]; exact len)
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp (covered (incl _ a m))
  obtain ⟨_, d, _⟩ := (accepted ok).1 r hr
  exact ⟨r, hr, (least_eq_iff d a).mp eq⟩

/-- For four-loop annihilation both runs and the number of retained
records can be checked by the reader. -/
theorem annihilation_proper {rs ss : List Row} {t u : Seen}
    (all : run (test (connectedRequest 1 2 4)) ∅ rs = some t) (total : t.size = 63540)
    (ok : run (test ⟨1,2,4,true,.all⟩) ∅ ss = some u) (num : u.size = 10584)
    (slice : (selected ⟨1,2,4,true,.all⟩ rs).length = 10584)
    (a : Diagram g) (m : Matches ⟨1,2,4,true,.all⟩ g) : ∃ r ∈ ss, Same r.input g := by
  apply filtered (n := 10) all (by decide) (by decide) _ ok (num.trans slice.symm) a m
  rw [total]
  exact QEDReferences.annihilation_connected

end Canon.QEDCoverage
