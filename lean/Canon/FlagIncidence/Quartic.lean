import Canon.FlagIncidence.Iso
import Canon.QuarticCheck.Slots

/-!
# Four slots per vertex, with an ordered cut

The slots and moves are those of the quartic checker. `Move.mul h g`
applies `g` first. The ordinary cut is a prefix of the caller's vertex
order. Its image under a transport need not be a prefix.
-/

namespace Canon.FlagIncidence

open QuarticCheck QuarticCheck.Matching Sparse.Coverage
open CycleSymmetry (Bij Size)

variable {n : Nat} {M N P : Matching n} {g h : Move n}
  {c d e : Fin n → Fin 2}

/-- Vertex colours supplied explicitly, slot colour 2 in the graph. -/
def coloured (M : Matching n) (c : Fin n → Fin 2) : Diagram 2 n (4 * n) where
  vertexColour := c
  flagColour _ := 0
  owner := vertex
  mate i := some (M i)
  reciprocal i j eq := by rw [← Option.some.inj eq, M.invol]
  distinct i h := M.ne i (Option.some.inj h)

/-- The first `left` vertices are on side 0. Side 1 is the complement. -/
def cut (left : Nat) (v : Fin n) : Fin 2 := if v.val < left then 0 else 1

/-- With the cut forgotten every vertex has colour 0. -/
abbrev quartic (M : Matching n) (left : Nat := n) := coloured M (cut left)

/-- Colour the target vertex by the side of its preimage. -/
def carry (g : Move n) (c : Fin n → Fin 2) (w : Fin n) := c (g.inv.on w)

@[simp] theorem carry_on (g : Move n) (c : Fin n → Fin 2) (v : Fin n) :
    carry g c (g.on v) = c v := by simp [carry]

theorem carry_iff : carry g c = d ↔ ∀ v, c v = d (g.on v) := by
  constructor
  · rintro rfl v
    exact (carry_on ..).symm
  · intro h
    funext w
    rw [carry, h, Move.on_on_inv]

theorem carry_mul (g h : Move n) (c : Fin n → Fin 2) :
    carry (h.mul g) c = carry h (carry g c) := by
  apply carry_iff.mpr
  intro v
  simp

/-- Equivalent formulations of preserving the two labelled sides. -/
theorem cut_iff {left right : Nat} : carry g (cut left) = cut right ↔
    ∀ v, v.val < left ↔ (g.on v).val < right := by
  rw [carry_iff]
  apply forall_congr'
  intro v
  unfold cut
  split <;> split <;> simp_all <;> omega

/-- Test the original left block on flag indices, as in a flat mate word. -/
theorem cut_slots_iff {left right : Nat} : carry g (cut left) = cut right ↔
    ∀ s, s.val < 4 * left ↔ (g s).val < 4 * right := by
  rw [cut_iff]
  constructor
  · intro a s
    have q := a (vertex s)
    rw [← Move.vertex_apply] at q
    simp only [vertex] at q
    omega
  · intro a v
    have q := a (slot v 0)
    simp only [Move.on, vertex, slot] at *
    omega

@[simp] theorem carry_unmarked (g : Move n) : carry g (cut n) = cut n :=
  cut_iff.mpr fun _ => iff_of_true (Fin.isLt _) (Fin.isLt _)

/-- Apply a permitted quartic pushforward to the vertices and their slots. -/
def ofMove (maps : Maps g M N) (colours : carry g c = d) :
    Transport (coloured M c) (coloured N d) where
  vertex := ⟨g.on, g.inv.on, g.on_inv_on, g.on_on_inv⟩
  flag := ⟨fun i => g i, fun j => g.inv j, g.inv_apply_apply, g.apply_inv_apply⟩
  vertices := carry_iff.mp colours
  flags _ := rfl
  owner := g.vertex_apply
  mate i := congrArg some (maps i)

/-- Reconstruct the block permutation, including its inverse slot table. -/
def toMove (t : Transport (coloured M c) (coloured N d)) : Move n where
  push := tab t.flag
  pull := tab t.flag.inv
  pull_push i := by simp [t.flag.left]
  push_pull i := by simp [t.flag.right]
  push_block i := by
    have owner (s : Slot n) : vertex (t.flag s) = t.vertex (vertex s) := t.owner s
    simp only [tab_apply, owner, vertex_slot]
  pull_block i := by
    have owner (s : Slot n) : vertex (t.flag.inv s) = t.vertex.inv (vertex s) := t.symm.owner s
    simp only [tab_apply, owner, vertex_slot]

@[simp] theorem toMove_apply (t : Transport (coloured M c) (coloured N d)) (i : Slot n) :
    toMove t i = t.flag i := tab_apply _ _

@[simp] theorem toMove_on (t : Transport (coloured M c) (coloured N d)) (v : Fin n) :
    (toMove t).on v = t.vertex v := by
  rw [Move.on, toMove_apply]
  exact (t.owner _).trans (congrArg t.vertex.toFun (vertex_slot v 0))

theorem toMove_maps (t : Transport (coloured M c) (coloured N d)) : Maps (toMove t) M N := by
  intro i
  rw [toMove_apply, toMove_apply]
  exact Option.some.inj (t.mate i)

theorem toMove_carry (t : Transport (coloured M c) (coloured N d)) : carry (toMove t) c = d := by
  apply carry_iff.mpr
  intro v
  rw [toMove_on]
  exact t.vertices v

theorem toMove_trans (t : Transport (coloured M c) (coloured N d))
    (u : Transport (coloured N d) (coloured P e)) :
    toMove (t.trans u) = (toMove u).mul (toMove t) := by
  apply Move.ext
  intro i
  rw [Move.mul_apply, toMove_apply, toMove_apply, toMove_apply]
  rfl

theorem toMove_symm (t : Transport (coloured M c) (coloured N d)) :
    toMove t.symm = (toMove t).inv := by
  apply Move.ext
  intro i
  apply (toMove t).inj
  rw [Move.apply_inv_apply, toMove_apply, toMove_apply]
  exact t.flag.right i

/-- No additional vertex or flag choices remain after reading a move. -/
def moveBij (M N : Matching n) (c d : Fin n → Fin 2) :
    Bij {g : Move n // Maps g M N ∧ carry g c = d}
      (Transport (coloured M c) (coloured N d)) where
  toFun g := ofMove g.property.1 g.property.2
  inv t := ⟨toMove t, toMove_maps t, toMove_carry t⟩
  left _ := Subtype.ext (Move.ext (fun i => toMove_apply _ i))
  right t := Transport.ext (toMove_on t) (toMove_apply t)

/-- The input automorphisms of the unmarked quartic atlas. -/
def autBij (M : Matching n) : Bij (Aut M) (Transport (quartic M) (quartic M)) where
  toFun a := ofMove a.property (carry_unmarked _)
  inv t := ⟨toMove t, toMove_maps t⟩
  left _ := Subtype.ext (Move.ext (fun i => toMove_apply _ i))
  right t := Transport.ext (toMove_on t) (toMove_apply t)

/-- The graph map records exactly these images in its first and second blocks. -/
def Displays (g : Move n) (p : Nat → Nat) : Prop :=
  (∀ v, p v.val = (g.on v).val) ∧ ∀ s, p (n + s.val) = n + (g s).val

theorem coloured_iso_iff {p : Nat → Nat} :
    Iso (coloured M c).graph (coloured N d).graph p ↔
      ∃ g, Maps g M N ∧ carry g c = d ∧ Displays g p := by
  rw [iso_iff]
  constructor
  · rintro ⟨t, h⟩
    refine ⟨toMove t, toMove_maps t, toMove_carry t, fun v => ?_, fun s => ?_⟩
    · rw [← h _ (by omega), Transport.push_vertex, toMove_on]
    · rw [← h _ (by omega), Transport.push_flag, toMove_apply]
  · rintro ⟨g, maps, col, hv, hf⟩
    refine ⟨ofMove maps col, fun x hx => ?_⟩
    rcases index_cases hx with ⟨v, rfl⟩ | ⟨s, rfl⟩
    · exact ((ofMove maps col).push_vertex v).trans (hv v).symm
    · exact ((ofMove maps col).push_flag s).trans (hf s).symm

theorem quartic_iso_iff {p : Nat → Nat} {left right : Nat} :
    Iso (quartic M left).graph (quartic N right).graph p ↔
      ∃ g, Maps g M N ∧ (∀ s, s.val < 4 * left ↔ (g s).val < 4 * right) ∧ Displays g p := by
  rw [coloured_iso_iff]
  simp only [cut_slots_iff]

/-- A supplied transport to a representative works also with the transported
cut. No assertion about which representative a search should select is needed. -/
theorem canonical_transport (maps : Maps g M N) (left : Nat) :
    ∃ p, Iso (quartic M left).graph (coloured N (carry g (cut left))).graph p ∧ Displays g p := by
  let t := ofMove maps (rfl : carry g (cut left) = _)
  exact ⟨t.push, t.iso, t.push_vertex, t.push_flag⟩

theorem same_iff : Same M N ↔ ∃ p, Iso (quartic M).graph (quartic N).graph p := by
  constructor
  · rintro ⟨g, maps⟩
    exact ⟨_, (ofMove maps (carry_unmarked g)).iso⟩
  · rintro ⟨_, h⟩
    obtain ⟨g, maps, _⟩ := coloured_iso_iff.mp h
    exact ⟨g, maps⟩

theorem aut_size_iff {s : Nat} :
    Size (Aut M) s ↔ Size (GraphMap (quartic M) (quartic M)) s := by
  rw [← size_iff]
  exact ⟨CycleSymmetry.Size.via (autBij M).symm, CycleSymmetry.Size.via (autBij M)⟩

end Canon.FlagIncidence
