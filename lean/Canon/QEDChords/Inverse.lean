import Canon.QEDChords.Decoration

/-!
# Reading a matching from a directed circle

The two distinguished tips do not occur as targets away from the root.
Look up the other external names in the supplied photon table.
-/

namespace Canon.QEDChords
open QEDGraph

variable {g h : Graph} {n p : Nat} {d e : Decoration n p}

private theorem label_iff (a : Valid g) (j : Nat) :
    j < g.externalPhotons.length ↔ ∃ v < g.size, g.mate v = g.size + j := by
  have eq : g.size + j ∈ g.externalPhotons ↔ j < g.externalPhotons.length := by
    rw [a.labels.mem_iff]
    simp
  rw [← eq, Graph.externalPhotons, photon_eq a.lengths]
  simp

/-- External labels are fixed by directed isomorphisms. -/
theorem names_eq (a : Valid g) (b : Valid h) (same : Same g h) :
    g.externalPhotons.length = h.externalPhotons.length := by
  have le {g h : Graph} (a : Valid g) (b : Valid h) (same : Same g h) :
      g.externalPhotons.length ≤ h.externalPhotons.length := by
    obtain ⟨_, iso⟩ := same
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨v, hv, hit⟩ := (label_iff a _).mp lt
    refine Nat.lt_irrefl _ ((label_iff b _).mpr ⟨_, iso.size ▸ (port_lt iso.perm).mpr hv, ?_⟩)
    rw [iso.photon _ hv, hit, port_of_le iso.perm (Nat.le_add_right ..), iso.size]
  exact Nat.le_antisymm (le a b same) (le b a same.symm)

namespace Rooted
variable (r : Rooted g n p)
include r

theorem single : Single g := by
  refine ⟨r.toValid, r.empty, ?_⟩
  rw [classify, List.length_mergeSort, r.cycles]; rfl

theorem least_eq : least g = g := by
  obtain ⟨c, root, _⟩ := r.single.canonical r.size (by rw [r.labels_count]; omega)
  have iso := image_iso r.single.diagram
  exact c.unique (iso.diagram r.single.diagram).toValid r.toValid r.toCircle root r.root ⟨_, iso.symm⟩

private theorem inside (v : Fin n) : v.val + 1 < g.size := by rw [r.size]; omega

private theorem bounds (v : Fin n) :
    0 < g.mate (v.val+1) ∧ g.mate (v.val+1) ≠ n+1 ∧ g.mate (v.val+1) < n+1+(p+1) := by
  have size := r.size
  have root := r.root
  have hv := r.inside v
  have ne : g.mate (v.val+1) ≠ g.size := fun eq =>
    Nat.succ_ne_zero _ (r.mate_inj hv (by omega) (eq.trans root.symm))
  by_cases lt : g.mate (v.val+1) < g.size
  · have back := (r.paired _ hv lt).2
    have nz : g.mate (v.val+1) ≠ 0 := by
      intro eq
      rw [eq, root] at back
      omega
    omega
  · have ext := (label_iff r.toValid (g.mate (v.val+1) - g.size)).mpr ⟨_, hv, by omega⟩
    rw [r.labels_count] at ext
    omega

private def target (v : Fin n) : {x : Tip n p // number x = g.mate (v.val+1)} :=
  have := r.bounds v
  if lt : g.mate (v.val+1) < n+1 then
    ⟨.inl ⟨g.mate (v.val+1)-1, by omega⟩, by simp only [number]; omega⟩
  else
    ⟨.inr ⟨g.mate (v.val+1)-(n+2), by omega⟩, by simp only [number]; omega⟩

private def contact (j : Fin p) : {v : Fin n // g.mate (v.val+1) = n+1+(j.val+1)} :=
  let x := n+1+(j.val+1)
  have mem : x ∈ g.photon := by
    obtain ⟨v, hv, hit⟩ := (label_iff r.toValid (j.val+1)).mp (by rw [r.labels_count]; omega)
    rw [photon_eq r.lengths]
    exact List.mem_map.mpr ⟨v, List.mem_range.mpr hv, by rw [hit, r.size]⟩
  let i := g.photon.idxOf x
  have lt : i < g.photon.length := List.idxOf_lt_length_iff.mpr mem
  have hit : g.mate i = x := by rw [Graph.mate, List.getElem?_eq_getElem lt, List.getElem_idxOf lt]; rfl
  have nz : i ≠ 0 := by
    intro eq
    rw [eq, r.root, r.size] at hit
    unfold x at hit
    omega
  have len := r.lengths.trans r.size
  ⟨⟨i-1, by omega⟩, by change g.mate (i-1+1) = x; rwa [Nat.sub_add_cancel (by omega)]⟩

end Rooted

/-- Invert the table on external labels, keeping the reciprocal internal entries. -/
def decode (r : Rooted g n p) : Decoration n p :=
  let mate : Tip n p → Tip n p := Sum.elim (fun v => (r.target v).val)
    (fun j => .inl (r.contact j).val)
  have spec (v : Fin n) : number (mate (.inl v)) = g.mate (v.val+1) := (r.target v).property
  have invol : ∀ x, mate (mate x) = x := by
    rintro (v | j)
    · cases h : mate (.inl v) with
      | inl w =>
        have hit : g.mate (v.val+1) = w.val+1 := (spec v).symm.trans (congrArg number h)
        have back := (r.paired _ (r.inside v) (hit.symm ▸ r.inside w)).2
        rw [hit] at back
        exact number_inj ((spec w).trans back)
      | inr j =>
        have hit : g.mate (v.val+1) = n+1+(j.val+1) := (spec v).symm.trans (congrArg number h)
        exact congrArg Sum.inl (Fin.ext (Nat.succ.inj (r.mate_inj
          (r.inside (r.contact j).val) (r.inside v) ((r.contact j).property.trans hit.symm))))
    · exact number_inj ((spec (r.contact j).val).trans (r.contact j).property)
  have free : ∀ x, mate x ≠ x := by
    rintro (v | j) eq
    · have hit : g.mate (v.val+1) = v.val+1 := (spec v).symm.trans (congrArg number eq)
      exact (r.paired _ (r.inside v) (hit.symm ▸ r.inside v)).1 hit
    · contradiction
  ⟨⟨mate, invol, free⟩, fun _ _ => nofun⟩

theorem decode_mate (r : Rooted g n p) (v : Fin n) :
    number ((decode r).val.mate (.inl v)) = g.mate (v.val+1) := (r.target v).property

theorem decode_encode (d : Decoration n p) : decode (encode_rooted d) = d :=
  decoration_ext fun i => number_inj ((decode_mate _ i).trans (encode_mate d i))

theorem Circle.eq_ring (c : Circle g n) : g = ring n g.photon := by
  have k := ring_circle n g.photon
  have eq : g.next = (ring n g.photon).next := by
    rw [next_eq g, next_eq (ring ..), c.size, k.size]
    refine List.map_congr_left fun v hv => ?_
    rw [List.mem_range] at hv
    by_cases h : v = n
    · rw [h, c.close, k.close]
    · rw [c.step v (by omega), k.step v (by omega)]
  change Graph.mk g.incoming g.next g.photon = Graph.mk [] (ring n g.photon).next g.photon
  rw [c.empty, eq]

theorem encode_decode (r : Rooted g n p) : encode (decode r) = g := by
  have a := encode_rooted (decode r)
  have eq : (encode (decode r)).photon = g.photon := by
    rw [photon_eq a.lengths, photon_eq r.lengths, a.size, r.size]
    refine List.map_congr_left fun v hv => ?_
    rw [List.mem_range] at hv
    cases v with
    | zero => rw [a.root, r.root, a.size, r.size]
    | succ i =>
      let v : Fin n := ⟨i, by omega⟩
      exact (encode_mate _ v).trans (decode_mate _ v)
  exact (a.eq_ring.trans (congrArg (ring n) eq)).trans r.eq_ring.symm

def rootedBij (n p : Nat) : CycleSymmetry.Bij (Decoration n p) {g // Rooted g n p} :=
  ⟨fun d => ⟨_, encode_rooted d⟩, fun g => decode g.property,
    decode_encode, fun g => Subtype.ext (encode_decode g.property)⟩

theorem encode_inj (eq : encode d = encode e) : d = e :=
  (rootedBij n p).inj (Subtype.ext eq)

theorem same_encode_iff : Same (encode d) (encode e) ↔ d = e := by
  have a := encode_rooted d
  have b := encode_rooted e
  exact ⟨fun h => encode_inj (a.toCircle.unique a.toValid b.toValid b.toCircle a.root b.root h),
    fun eq => eq ▸ Same.refl _⟩

theorem Single.rooted (s : Single g) (size : g.size = n+1) (names : g.externalPhotons.length = p+1) :
    Rooted (least g) n p := by
  obtain ⟨c, root, _⟩ := s.canonical size (by omega)
  have iso := image_iso s.diagram
  have b := (iso.diagram s.diagram).toValid
  exact ⟨b, c, root, (names_eq b s.toValid ⟨_, iso.symm⟩).trans names⟩

/-- A unique decoration and a unique transport, witnessed by the existing image. -/
theorem Single.unique_decoration (s : Single g) (size : g.size = n+1)
    (names : g.externalPhotons.length = p+1) :
    ∃ d : Decoration n p, Iso (result g).image g (encode d) ∧
      ∀ e : Decoration n p, ∀ σ, Iso σ g (encode e) → e = d ∧ σ = (result g).image := by
  let r := s.rooted size names
  have iso : Iso (result g).image g (encode (decode r)) := by
    rw [encode_decode]; exact image_iso s.diagram
  refine ⟨_, iso, fun e σ other => ?_⟩
  have eq := same_encode_iff.mp ⟨_, other.symm.trans iso⟩
  subst e
  exact ⟨rfl, s.transport_unique (by omega) other iso⟩

end Canon.QEDChords
