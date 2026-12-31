import Canon.FlagIncidence.Side

/-!
# Free and pinned piece frames

Extend a local transport by the identity off its side. Restriction undoes
this operation on every move accepted by the corresponding ambient frame.
-/

namespace Canon.FlagIncidence.Side

open QuarticCheck Glued
open CycleSymmetry (Bij)

variable {n : Nat} {C : Glued.Side n} {M : Matching n} {g : Move n}

abbrev Symmetry (M : Matching n) (C : Glued.Side n) := Transport (diagram C M) (diagram C M)

private theorem commutes (t : Symmetry M C) (i : Slot (count C)) :
    wire C M (t.flag i) = t.flag (wire C M i) := by
  have as_wire (j : Slot (count C)) : ((diagram C M).mate j).getD j = wire C M j := by
    simp only [diagram]
    split <;> simp_all
  rw [← as_wire, ← as_wire, t.mate]
  cases (diagram C M).mate i <;> rfl

private def push (t : Symmetry M C) (s : Slot n) : Slot n :=
  if h : C (vertex s) then embed C (t.flag (localSlot C s h)) else s

private theorem push_embed (t : Symmetry M C) (i : Slot (count C)) :
    push t (embed C i) = embed C (t.flag i) := by
  rw [push, dite_eq_left (selected C i), local_embed]

private theorem undo (t : Symmetry M C) (s : Slot n) : push t.symm (push t s) = s := by
  by_cases h : C (vertex s)
  · have eq : push t s = embed C (t.flag (localSlot C s h)) := dite_eq_left h
    rw [eq, push_embed]
    change embed C (t.flag.inv (t.flag _)) = _
    rw [t.flag.left, embed_local]
  · simp [push, h]

private theorem block (t : Symmetry M C) (s : Slot n) :
    vertex (push t s) = vertex (push t (slot (vertex s) 0)) := by
  have owner (i : Slot (count C)) : vertex (t.flag i) = t.vertex (vertex i) := t.owner i
  simp only [push, vertex_slot]
  split <;> simp [owner, localSlot]

def extend (t : Symmetry M C) : Move n where
  push := tab (push t)
  pull := tab (push t.symm)
  pull_push s := by simpa only [tab_apply] using undo t s
  push_pull s := by rw [tab_apply, tab_apply]; exact undo t.symm s
  push_block s := by simpa only [tab_apply] using block t s
  pull_block s := by simpa only [tab_apply] using block t.symm s

theorem extend_embed (t : Symmetry M C) (i : Slot (count C)) :
    extend t (embed C i) = embed C (t.flag i) :=
  (tab_apply _ _).trans (push_embed t i)

theorem extend_outside (t : Symmetry M C) (s : Slot n) (h : C (vertex s) = false) :
    extend t s = s := (tab_apply _ _).trans (dite_eq_right (by simp [h]))

theorem extend_fix (t : Symmetry M C) : (piece M C).Fix (extend t) := by
  refine piece_iff.mpr ⟨fun s => ?_, extend_outside t⟩
  cases h : C (vertex s) with
  | false => simp [extend_outside t s h, internal, h]
  | true =>
    obtain ⟨i, rfl⟩ : ∃ i, embed C i = s := ⟨_, embed_local C s h⟩
    rw [extend_embed, ← embed_wire, ← embed_wire, extend_embed, commutes]

private theorem enter_inj (C : Glued.Side n) : Function.Injective (enter C) := by
  intro i j h
  have e := index_enter C i (active C i)
  simp only [h, index_enter] at e
  exact e.symm

private def vertexMap (p : Glued.Preserves C g) (i : Fin (count C)) :=
  index C (g.on (enter C i)) ((p _).trans (active C i))

private def slotMap (p : Glued.Preserves C g) (i : Slot (count C)) :=
  localSlot C (g (embed C i)) ((p.slot _).trans (selected C i))

private theorem slotMap_wire (p : (piece M C).Fix g) (i : Slot (count C)) :
    wire C M (slotMap (side_of_piece p) i) = slotMap (side_of_piece p) (wire C M i) := by
  apply embed_inj C
  simp only [slotMap, embed_wire, embed_local, (piece_iff.mp p).1]

/-- Restrict both permutations, respecting their inverse tables. -/
def restrict (p : (piece M C).Fix g) : Symmetry M C where
  vertex :=
    { toFun := vertexMap (side_of_piece p)
      inv := vertexMap (side_of_piece p).inv
      left _ := by apply enter_inj C; simp [vertexMap]
      right _ := by apply enter_inj C; simp [vertexMap] }
  flag :=
    { toFun := slotMap (side_of_piece p)
      inv := slotMap (side_of_piece p).inv
      left _ := by apply embed_inj C; simp [slotMap]
      right _ := by apply embed_inj C; simp [slotMap] }
  vertices _ := by simp [diagram, cut]
  flags _ := rfl
  owner i := by
    apply enter_inj C
    change enter C (vertex (slotMap (side_of_piece p) i)) = enter C (vertexMap (side_of_piece p) (vertex i))
    rw [← embed_vertex, slotMap, embed_local, Move.vertex_apply, embed_vertex, vertexMap, enter_index]
  mate i := by
    have inj : Function.Injective (slotMap (side_of_piece p)) := by
      intro i j e
      apply embed_inj C
      apply g.inj
      simpa only [slotMap, embed_local] using congrArg (embed C) e
    simp only [diagram, slotMap_wire p, inj.eq_iff]
    split <;> rfl

theorem embed_restrict (p : (piece M C).Fix g) (i : Slot (count C)) :
    embed C ((restrict p).flag i) = g (embed C i) := embed_local ..

private theorem move_ext {h : Move n} (p : (piece M C).Fix g) (q : (piece M C).Fix h)
    (e : ∀ i, g (embed C i) = h (embed C i)) : g = h := by
  apply Move.ext
  intro s
  cases hs : C (vertex s) with
  | true => simpa only [embed_local] using e (localSlot C s hs)
  | false => rw [external_fixed p _ hs, external_fixed q _ hs]

theorem extend_restrict (p : (piece M C).Fix g) : extend (restrict p) = g := by
  apply move_ext (extend_fix _) p
  intro i
  rw [extend_embed, embed_restrict]

theorem restrict_extend (t : Symmetry M C) : restrict (extend_fix t) = t := by
  have hf (i : Slot (count C)) : (restrict (extend_fix t)).flag i = t.flag i := by
    apply embed_inj C
    rw [embed_restrict, extend_embed]
  refine Transport.ext (fun v => ?_) hf
  have owner (u : Symmetry M C) : vertex (u.flag (slot v 0)) = u.vertex v :=
    (u.owner _).trans (congrArg u.vertex.toFun (vertex_slot v 0))
  rw [← owner, ← owner, hf]

theorem extend_trans (a b : Symmetry M C) :
    extend (a.trans b) = (extend b).mul (extend a) := by
  apply move_ext (extend_fix _) ((piece M C).subgroup.mul (extend_fix a) (extend_fix b))
  intro i
  change _ = (extend b).mul (extend a) (embed C i)
  rw [Move.mul_apply, extend_embed, extend_embed, extend_embed]
  rfl

def free (M : Matching n) (C : Glued.Side n) : Framing (diagram C M) (piece M C) where
  equiv :=
    { toFun t := ⟨extend t, extend_fix t⟩
      inv g := restrict g.property
      left := restrict_extend
      right g := Subtype.ext (extend_restrict g.property) }
  mul := extend_trans

theorem kernel_extend (t : Symmetry M C) : (kernel M C).Fix (extend t) ↔ t.FixesBoundary := by
  rw [kernel_iff, t.fixesBoundary_iff]
  constructor
  · intro h i hi
    apply embed_inj C
    rw [← extend_embed, h.2 _ ((open_iff C M i).mp hi)]
  · refine fun h => ⟨extend_fix _, fun s hs => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, embed C i = s := ⟨_, embed_local C s (mem_legs.mp hs).1⟩
    rw [extend_embed, h _ ((open_iff C M i).mpr hs)]

def pinned (M : Matching n) (C : Glued.Side n) : Framing (diagram C M).pin (kernel M C) where
  equiv := (pinBij (diagram C M) (diagram C M)).trans
    { toFun t := ⟨extend t.val, (kernel_extend _).mpr t.property⟩
      inv g := ⟨restrict (kernel_iff.mp g.property).1,
        (kernel_extend _).mp (by rw [extend_restrict]; exact g.property)⟩
      left t := Subtype.ext (restrict_extend t.val)
      right g := Subtype.ext (extend_restrict (kernel_iff.mp g.property).1) }
  mul a b := extend_trans a.unpin b.unpin

end Canon.FlagIncidence.Side
