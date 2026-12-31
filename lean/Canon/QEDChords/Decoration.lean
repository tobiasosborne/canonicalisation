import Canon.QEDChords.Orbit
import Canon.QEDCountsPhoton

/-!
# Rooted photon decorations

Remove the vertex of photon zero and the label zero itself. With n other
vertices and p other photons, the remaining data are an attached matching
on `Fin n ⊕ Fin p`. Both conversions use the concrete graph tables.
-/

namespace Canon.QEDChords

open QEDGraph QuarticCounts
open QEDCounts (Attached)

abbrev Tip (n p : Nat) := Fin n ⊕ Fin p

/-- An internal pair is an unoriented photon chord. A named external
photon must end on a vertex. -/
abbrev Decoration (n p : Nat) := {m : Matching (Tip n p) // Attached m}

/-- Valid tables in arrow order with vertex and photon zero paired. -/
structure Rooted (g : Graph) (n p : Nat) : Prop extends Valid g, Circle g n where
  root : g.mate 0 = g.size
  labels_count : g.externalPhotons.length = p + 1

variable {g : Graph} {n p : Nat} {d e : Decoration n p}

/-- Skip the distinguished vertex and the distinguished photon. -/
def number : Tip n p → Nat
  | .inl v => v.val + 1
  | .inr j => n + 1 + (j.val + 1)

theorem number_inj {x y : Tip n p} (eq : number x = number y) : x = y := by
  cases x <;> cases y <;> simp [number] at * <;> omega

theorem number_ne (x : Tip n p) : number x ≠ n + 1 := by
  cases x <;> simp only [number] <;> omega

/-- A decoration is determined by the photon targets at its vertices. -/
theorem decoration_ext (h : ∀ i : Fin n, d.val.mate (.inl i) = e.val.mate (.inl i)) : d = e := by
  refine Subtype.ext (Matching.ext fun x => ?_)
  cases x with
  | inl v => exact h v
  | inr j =>
    cases a : d.val.mate (.inr j) with
    | inr k => exact absurd a (d.property _ _)
    | inl v =>
      have back := QEDCounts.mate_back a
      rw [h] at back
      exact (QEDCounts.mate_back back).symm

/-- Build the numbered circle in the existing graph representation. -/
def encode (d : Decoration n p) : Graph :=
  ring n ((n + 1) :: (List.finRange n).map (fun v => number (d.val.mate (.inl v))))

theorem encode_circle (d : Decoration n p) : Circle (encode d) n := ring_circle _ _

theorem encode_root (d : Decoration n p) : (encode d).mate 0 = n+1 := rfl

theorem encode_mate (d : Decoration n p) (v : Fin n) :
    (encode d).mate (v.val + 1) = number (d.val.mate (.inl v)) := by
  have lt : v.val < (List.finRange n).length := by simp
  simp only [Graph.mate, encode, ring, List.getElem?_cons_succ, List.getElem?_map,
    List.getElem?_eq_getElem lt, List.getElem_finRange]
  rfl

private theorem encode_paired (d : Decoration n p) :
    ∀ v < (encode d).size, (encode d).mate v < (encode d).size →
      (encode d).mate v ≠ v ∧ (encode d).mate ((encode d).mate v) = v := by
  rw [(encode_circle d).size]
  intro v hv hm
  cases v with
  | zero => rw [encode_root] at hm; omega
  | succ v =>
    let i : Fin n := ⟨v, by omega⟩
    rw [encode_mate d i] at hm ⊢
    cases h : d.val.mate (.inl i) with
    | inr j => rw [h, number] at hm; omega
    | inl j =>
      have ne : j ≠ i := fun e => d.val.free _ (h.trans (congrArg Sum.inl e))
      rw [number, encode_mate d j, QEDCounts.mate_back h, number]
      exact ⟨fun eq => ne (Fin.ext (Nat.succ.inj eq)), rfl⟩

private theorem encode_labels (d : Decoration n p) :
    (encode d).externalPhotons.Perm ((List.range (p+1)).map (n+1 + ·)) := by
  have nd : (encode d).photon.Nodup := by
    change ((n + 1) :: (List.finRange n).map
      (fun v => number (d.val.mate (.inl v)))).Nodup
    rw [List.nodup_cons, List.Nodup, List.pairwise_map]
    refine ⟨fun mem => ?_, (List.nodup_finRange n).imp fun ne eq =>
      ne (Sum.inl.inj (d.val.mate_inj (number_inj eq)))⟩
    obtain ⟨v, _, h⟩ := List.mem_map.mp mem
    exact number_ne _ h
  have names : ((List.range (p+1)).map (n+1 + ·)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp fun ne eq => ne (Nat.add_left_cancel eq)
  rw [Graph.externalPhotons, (encode_circle d).size]
  refine (List.perm_ext_iff_of_nodup (nd.filter _) names).mpr fun x => ?_
  simp only [List.mem_filter, encode, ring, List.mem_cons, List.mem_map, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨rfl | ⟨v, _, rfl⟩, le⟩
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · cases h : d.val.mate (.inl v) with
      | inl w => rw [h, number] at le; omega
      | inr j => exact ⟨j.val+1, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, by omega⟩
    cases j with
    | zero => exact .inl rfl
    | succ j =>
      let i : Fin p := ⟨j, by omega⟩
      cases h : d.val.mate (.inr i) with
      | inr q => exact absurd h (d.property _ _)
      | inl v =>
        exact .inr ⟨v, List.mem_finRange v, by rw [QEDCounts.mate_back h]; rfl⟩

theorem encode_rooted (d : Decoration n p) : Rooted (encode d) n p := by
  have c := encode_circle d
  have lab := encode_labels d
  have l := lab.length_eq
  rw [List.length_map, List.length_range] at l
  refine ⟨⟨?_, by simp [c.empty], ?_, encode_paired d, ?_⟩, c, ?_, l⟩
  · rw [c.size]; simp [encode, ring]
  · rw [c.size, c.empty, List.nil_append, List.length_nil, Nat.add_zero]
    exact ring_fermions _ _
  · rw [l, c.size]; exact lab
  · rw [encode_root, c.size]

end Canon.QEDChords
