import Canon.FlagIncidence.Glued

/-!
# Local coordinates of an arbitrary side

Compress selected vertices in increasing order and retain all four places
at each vertex. Cutting the matching in these coordinates gives exactly
the partial word used by the glued checker, including its free sentinel.
-/

namespace Canon.FlagIncidence.Side

open QuarticCheck Glued

variable {n : Nat} (C : Glued.Side n)

def vertices := (List.finRange n).filter C
abbrev count := (vertices C).length

def enter (v : Fin (count C)) : Fin n := (vertices C).get v

theorem active (v : Fin (count C)) : C (enter C v) = true :=
  (List.mem_filter.mp (List.get_mem (vertices C) v)).2

def index (v : Fin n) (h : C v = true) : Fin (count C) :=
  ⟨(vertices C).idxOf v, List.idxOf_lt_length_iff.mpr (by simp [vertices, h])⟩

@[simp] theorem enter_index (v : Fin n) (h : C v = true) : enter C (index C v h) = v :=
  List.getElem_idxOf (index C v h).isLt

@[simp] theorem index_enter (v : Fin (count C)) (h : C (enter C v) = true) :
    index C (enter C v) h = v :=
  Fin.ext (List.Nodup.idxOf_getElem ((List.nodup_finRange n).filter C) v.val v.isLt)

/-- Embed one local flag at its original place in the ambient word. -/
def embed (s : Slot (count C)) : Slot n := slot (enter C (vertex s)) (place s)

@[simp] theorem embed_vertex (s : Slot (count C)) :
    vertex (embed C s) = enter C (vertex s) := vertex_slot ..

theorem selected (s : Slot (count C)) : C (vertex (embed C s)) = true := by simp [active]

def localSlot (s : Slot n) (h : C (vertex s) = true) : Slot (count C) :=
  slot (index C (vertex s) h) (place s)

@[simp] theorem embed_local (s : Slot n) (h : C (vertex s) = true) :
    embed C (localSlot C s h) = s := by simp [embed, localSlot]

@[simp] theorem local_embed (s : Slot (count C)) (h : C (vertex (embed C s)) = true) :
    localSlot C (embed C s) h = s := by simp [localSlot, embed]

theorem embed_inj : Function.Injective (embed C) := by
  intro i j e
  have eq := local_embed C i (selected C i)
  simp only [e, local_embed] at eq
  exact eq.symm

private theorem increasing {s t : Slot (count C)} (st : s < t) : embed C s < embed C t := by
  have lt {i j : Fin (count C)} (h : i < j) : enter C i < enter C j :=
    List.pairwise_iff_getElem.mp ((List.pairwise_lt_finRange n).filter C) _ _ i.isLt j.isLt h
  by_cases h : vertex s = vertex t
  · have hp : place s < place t := by
      simp only [Fin.lt_def, Fin.ext_iff, vertex, place] at h st ⊢
      omega
    unfold embed
    rw [h]
    simp only [Fin.lt_def, slot] at hp ⊢
    omega
  · have hv := lt (i := vertex s) (j := vertex t) (by
      simp only [Fin.lt_def, Fin.ext_iff, vertex] at h st ⊢
      omega)
    simp only [Fin.lt_def, embed, slot] at hv ⊢
    omega

/-- In particular, a side need not be a contiguous interval. -/
theorem flags_eq : flags C = (List.finRange (4 * count C)).map (embed C) := by
  have a : (flags C).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have b : ((List.finRange (4 * count C)).map (embed C)).Pairwise (· < ·) :=
    List.pairwise_map.mpr ((List.pairwise_lt_finRange _).imp (increasing C))
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h j => (Fin.lt_asymm h j).elim) a b
  apply (List.perm_ext_iff_of_nodup (a.imp Fin.ne_of_lt) (b.imp Fin.ne_of_lt)).mpr
  intro s
  rw [mem_flags, List.mem_map]
  exact ⟨fun h => ⟨_, List.mem_finRange _, embed_local C s h⟩,
    fun ⟨i, _, e⟩ => e ▸ selected C i⟩

@[simp] theorem flags_length : (flags C).length = 4 * count C := by simp [flags_eq]

private theorem position (s : Slot (count C)) : (flags C).idxOf (embed C s) = s.val := by
  have h : s.val < (flags C).length := by simp
  have get : (flags C)[s.val] = embed C s := by
    simp only [flags_eq, List.getElem_map, List.getElem_finRange]
    rfl
  rw [← get]
  exact List.Nodup.idxOf_getElem ((List.nodup_finRange _).filter _) _ h

variable (M : Matching n)

private theorem active_wire (i : Slot (count C)) :
    C (vertex (internal M C (embed C i))) = true := by
  simp only [internal, selected, Bool.true_and]
  split
  · assumption
  · exact selected C i

/-- The internal wiring, using fixed points for legs just as in a frame. -/
def wire (i : Slot (count C)) := localSlot C (internal M C (embed C i)) (active_wire C M i)

theorem embed_wire (i : Slot (count C)) :
    embed C (wire C M i) = internal M C (embed C i) := embed_local ..

theorem twice (i : Slot (count C)) : wire C M (wire C M i) = i := by
  apply embed_inj C
  rw [embed_wire, embed_wire, internal_twice]

theorem fixed_iff (i : Slot (count C)) :
    wire C M i = i ↔ C (vertex (M (embed C i))) = false := by
  have e : wire C M i ≠ i ↔ C (vertex (M (embed C i))) = true := by
    rw [ne_eq, ← not_congr (embed_inj C).eq_iff, embed_wire, ← ne_eq, internal_eq,
      selected C i, eq_self, true_and]
  simp only [← Bool.not_eq_true, ← e, ne_eq, Decidable.not_not]

/-- Change from fixed points to missing mates for incidence. -/
def diagram : Diagram 2 (count C) (4 * count C) where
  vertexColour := cut (count C)
  flagColour _ := 0
  owner := vertex
  mate i := if wire C M i = i then none else some (wire C M i)
  reciprocal i j h := by
    split at h
    · contradiction
    · rename_i ne
      rw [← Option.some.inj h, twice, ite_eq_right (Ne.symm ne)]
  distinct i := by split <;> simp_all

@[simp] theorem open_iff (i : Slot (count C)) :
    (diagram C M).mate i = none ↔ embed C i ∈ legs M C := by
  simp [diagram, mem_legs, fixed_iff, active]

/-- The local word is literally the one in the caller's split, even
when a mate lies outside the selected side. -/
theorem word : pieceWord (diagram C M) = (part M C).toArray := by
  refine Array.ext (by simp [part]) fun j hj _ => ?_
  rw [pieceWord_size] at hj
  let i : Slot (count C) := ⟨j, hj⟩
  have get : (flags C)[j]'(by simpa using hj) = embed C i := by
    simp only [flags_eq, List.getElem_map, List.getElem_finRange]
    rfl
  simp only [part, List.getElem_toArray, List.getElem_map, get, pieceWord, Array.getElem_ofFn]
  change (((diagram C M).mate i).map Fin.val).getD _ = _
  cases e : C (vertex (M (embed C i))) with
  | false =>
    rw [List.idxOf_eq_length (by simp [e]), flags_length]
    simp [diagram, fixed_iff, e]
  | true =>
    have eq : embed C (wire C M i) = M (embed C i) := by
      rw [embed_wire, internal, ite_eq_left (by simp [e, active])]
    simp only [diagram, fixed_iff, e, Bool.true_eq_false, ite_false, Option.map_some, Option.getD_some]
    rw [← eq, position]

theorem read : readPiece (count C) (part M C).toArray = some (diagram C M) :=
  readPiece_iff.mpr ⟨rfl, rfl, rfl, word C M⟩

end Canon.FlagIncidence.Side
