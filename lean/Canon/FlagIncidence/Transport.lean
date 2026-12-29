import Canon.Composition
import Canon.CycleSymmetry
import Canon.FlagIncidence.Diagram

/-!
# Transporting vertices and flags

Both maps send old occurrences to new occurrences. `t.trans u` applies
`t` first. The action on graph indices is faithful, including isolated
vertices and exchanges of two otherwise indistinguishable slots.
-/

namespace Canon.FlagIncidence

open CycleSymmetry (Bij)

variable {k n f m g l r : Nat}

/-- All colour-preserving changes of presentation respecting incidence
and matching. No further restriction on the local slot groups is imposed. -/
structure Transport (D : Diagram k n f) (E : Diagram k m g) where
  vertex : Bij (Fin n) (Fin m)
  flag : Bij (Fin f) (Fin g)
  vertices : ∀ v, D.vertexColour v = E.vertexColour (vertex v)
  flags : ∀ i, D.flagColour i = E.flagColour (flag i)
  owner : ∀ i, E.owner (flag i) = vertex (D.owner i)
  mate : ∀ i, E.mate (flag i) = (D.mate i).map flag

variable {D : Diagram k n f} {E : Diagram k m g} {F : Diagram k l r}

namespace Transport

@[ext] theorem ext {t u : Transport D E} (hv : ∀ v, t.vertex v = u.vertex v)
    (hf : ∀ i, t.flag i = u.flag i) : t = u := by
  have a := Bij.ext hv
  have b := Bij.ext hf
  cases t; cases u; cases a; cases b; rfl

def refl (D : Diagram k n f) : Transport D D where
  vertex := .refl _
  flag := .refl _
  vertices _ := rfl
  flags _ := rfl
  owner _ := rfl
  mate i := by simp [Bij.refl]

def trans (t : Transport D E) (u : Transport E F) : Transport D F where
  vertex := t.vertex.trans u.vertex
  flag := t.flag.trans u.flag
  vertices v := (t.vertices v).trans (u.vertices _)
  flags i := (t.flags i).trans (u.flags _)
  owner i := by simp only [Bij.trans, u.owner, t.owner]
  mate i := by simp only [Bij.trans, u.mate, t.mate, Option.map_map, Function.comp_def]

def symm (t : Transport D E) : Transport E D where
  vertex := t.vertex.symm
  flag := t.flag.symm
  vertices v := by rw [t.vertices, Bij.symm, t.vertex.right]
  flags i := by rw [t.flags, Bij.symm, t.flag.right]
  owner i := by
    apply t.vertex.inj
    rw [← t.owner, Bij.symm, Bij.symm, t.flag.right, t.vertex.right]
  mate i := by
    have h := t.mate (t.flag.inv i)
    rw [t.flag.right] at h
    rw [h, Option.map_map]
    simp [Bij.symm, Function.comp_def, t.flag.left]

@[simp] theorem trans_symm (t : Transport D E) : t.trans t.symm = refl D :=
  ext t.vertex.left t.flag.left

@[simp] theorem symm_trans (t : Transport D E) : t.symm.trans t = refl E :=
  ext t.vertex.right t.flag.right

/-- The slot permutation at each vertex, including the empty fibre. -/
def slots (t : Transport D E) (v : Fin n) :
    Bij {i // D.owner i = v} {j // E.owner j = t.vertex v} where
  toFun i := ⟨t.flag i.val, by rw [t.owner, i.property]⟩
  inv j := ⟨t.flag.inv j.val, t.vertex.inj (by rw [← t.owner, t.flag.right, j.property])⟩
  left i := Subtype.ext (t.flag.left _)
  right j := Subtype.ext (t.flag.right _)

theorem open_iff (t : Transport D E) (i : Fin f) :
    E.mate (t.flag i) = none ↔ D.mate i = none := by simp [t.mate]

/-- The induced boundary map retains the individual open occurrences. -/
def boundary (t : Transport D E) : Bij {i // D.mate i = none} {j // E.mate j = none} where
  toFun i := ⟨t.flag i.val, (t.open_iff _).mpr i.property⟩
  inv j := ⟨t.flag.inv j.val, (t.symm.open_iff _).mpr j.property⟩
  left _ := Subtype.ext (t.flag.left _)
  right _ := Subtype.ext (t.flag.right _)

/-- All routes to a fixed representative, indexed without repetition
by the automorphisms of the original diagram. -/
def routes (t : Transport D E) : Bij (Transport D D) (Transport D E) where
  toFun a := a.trans t
  inv u := u.trans t.symm
  left _ := ext (fun _ => t.vertex.left _) (fun _ => t.flag.left _)
  right _ := ext (fun _ => t.vertex.right _) (fun _ => t.flag.right _)

/-- The graph pushforward, extended by the identity off the finite range. -/
def push (t : Transport D E) (x : Nat) : Nat :=
  if hv : x < n then (t.vertex ⟨x, hv⟩).val
  else if hi : x - n < f then m + (t.flag ⟨x - n, hi⟩).val
  else x

@[simp] theorem push_vertex (t : Transport D E) (v : Fin n) :
    t.push v.val = (t.vertex v).val := by simp [push]

@[simp] theorem push_flag (t : Transport D E) (i : Fin f) :
    t.push (n + i.val) = m + (t.flag i).val := by
  simp [push, show ¬n + i.val < n by omega]

theorem outside (t : Transport D E) {x : Nat} (hx : n + f ≤ x) : t.push x = x := by
  simp [push, show ¬x < n by omega, show ¬x - n < f by omega]

theorem inside (t : Transport D E) {x : Nat} (hx : x < n + f) : t.push x < m + g := by
  rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · rw [push_vertex]; omega
  · rw [push_flag]; omega

/-- Agreement only on real graph indices already forces equality. -/
theorem faithful {t u : Transport D E} (h : ∀ x, x < n + f → t.push x = u.push x) :
    t = u := by
  refine ext (fun v => Fin.ext ?_) (fun i => Fin.ext ?_)
  · simpa only [push_vertex] using h v.val (by omega)
  · simpa only [push_flag, Nat.add_right_inj] using h (n + i.val) (by omega)

private theorem cancel (t : Transport D E) {x : Nat} (hx : x < n + f) :
    t.symm.push (t.push x) = x := by
  rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · rw [push_vertex, push_vertex]
    exact congrArg Fin.val (t.vertex.left v)
  · rw [push_flag, push_flag]
    exact congrArg (fun j => n + j.val) (t.flag.left i)

theorem perm (t : Transport D E) :
    ((List.range (n + f)).map t.push).Perm (List.range (m + g)) := by
  have nd : ((List.range (n + f)).map t.push).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.nodup_range.imp_of_mem fun {i j} hi hj ne e => ne ?_
    rw [← t.cancel (List.mem_range.mp hi), e, t.cancel (List.mem_range.mp hj)]
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro y
  simp only [List.mem_map, List.mem_range]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ t.inside hx,
    fun hy => ⟨_, t.symm.inside hy, t.symm.cancel hy⟩⟩

@[simp] theorem push_refl (D : Diagram k n f) : (refl D).push = id := by
  funext x
  by_cases hx : x < n + f
  · rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
    · exact (refl D).push_vertex v
    · exact (refl D).push_flag i
  · exact (refl D).outside (by omega)

@[simp] theorem push_trans (t : Transport D E) (u : Transport E F) :
    (t.trans u).push = u.push ∘ t.push := by
  funext x
  rw [Function.comp_apply]
  by_cases hx : x < n + f
  · rcases index_cases hx with ⟨v, rfl⟩ | ⟨i, rfl⟩
    · rw [push_vertex, push_vertex, push_vertex]; rfl
    · rw [push_flag, push_flag, push_flag]; rfl
  · have size : n + f = m + g := by simpa using t.perm.length_eq
    rw [outside _ (by omega), outside t (by omega), outside u (by omega)]

/-- Acting first by `a` and then by `b` multiplies in that order. -/
def group (D : Diagram k n f) : Composition.Group (Transport D D) where
  one := refl D
  mul := trans
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul := symm_trans
  mul_inv := trans_symm

def action (D : Diagram k n f) : Composition.RightAction (group D) (Fin (n + f)) where
  act x a := ⟨a.push x.val, a.inside x.isLt⟩
  act_one x := Fin.ext (congrFun (push_refl D) x.val)
  act_mul x a b := Fin.ext (congrFun (a.push_trans b).symm x.val)

end Transport
end Canon.FlagIncidence
