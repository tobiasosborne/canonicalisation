import Canon.FlagIncidence.Replay
import Canon.Glued

/-!
# From checked sparse generators to glued frames

An incidence graph and a frame may have different numbers of slots. A
frame describing one side of a cut fixes the other side pointwise. Only
the active slots need appear in the sparse instance.
-/

namespace Canon.FlagIncidence

open QuarticCheck QuarticCheck.Matching Sparse
open CycleSymmetry (Bij Size)

variable {n k m f : Nat} {D : Diagram k m f} {A : Glued.Frame n} {c : Coverage.Certificate}

/-- A group correspondence with a frame on the ambient quartic word.
Products of moves apply the right operand first. -/
structure Framing (D : Diagram k m f) (A : Glued.Frame n) where
  equiv : Bij (Transport D D) {g // A.Fix g}
  mul : ∀ a b, (equiv (a.trans b)).val = (equiv b).val.mul (equiv a).val

namespace Framing

variable (F : Framing D A)

def project (t : Transport D D) : Move n := (F.equiv t).val

theorem one : F.project (.refl D) = Move.one n := by
  let e := F.project (.refl D)
  have idempotent : e = e.mul e := F.mul (.refl D) (.refl D)
  apply Move.ext
  intro i
  have fixed : e (e i) = e i := by rw [← Move.mul_apply, ← idempotent]
  exact (e.inj fixed).trans (Move.one_apply _).symm

theorem inv (a : Transport D D) : F.project a.symm = (F.project a).inv := by
  have e : F.project (a.symm.trans a) = (F.project a).mul (F.project a.symm) := F.mul _ _
  rw [Transport.symm_trans, F.one] at e
  apply Move.ext
  intro s
  apply (F.project a).inj
  rw [Move.apply_inv_apply, ← Move.mul_apply, ← e, Move.one_apply]

/-- Retain all the submitted generators in the same order. -/
def generators (v : Coverage.Verified D.graph c) : List (Move n) :=
  (checkedGenerators v).map F.project

private theorem generated (v : Coverage.Verified D.graph c) (a : Transport D D) :
    Schreier.Generated (Glued.moves n) (F.generators v) (F.project a) := by
  have h := checked_full v a
  induction h with
  | one =>
    rw [show (Transport.group D).one = Transport.refl D from rfl, F.one]
    exact .one
  | gen hm => exact .gen (List.mem_map_of_mem hm)
  | mul _ _ ih ij =>
    rw [show ∀ x y, F.project ((Transport.group D).mul x y) =
      (Glued.moves n).mul (F.project x) (F.project y) from F.mul]
    exact .mul ih ij
  | inv _ ih =>
    rw [show ∀ x, F.project ((Transport.group D).inv x) = (F.project x).inv from F.inv]
    exact .inv ih

/-- The same exact generation and order statement used by the independent
frame verifier. The list in the order proof is only a logical witness. -/
theorem exact (v : Coverage.Verified D.graph c) :
    Glued.Exact (Glued.moves n) A.Fix (F.generators v) c.order := by
  refine ⟨?_, ?_, ?_⟩
  · intro g mem
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp mem
    exact (F.equiv t).property
  · intro g h
    have e : F.project (F.equiv.inv ⟨g, h⟩) = g := congrArg Subtype.val (F.equiv.right _)
    exact e ▸ F.generated v (F.equiv.inv ⟨g, h⟩)
  · obtain ⟨xs, nd, all, len⟩ := QuarticCheck.Size.enumerate
      (CycleSymmetry.Size.via F.equiv.symm (checked_order v))
    refine ⟨xs.map Subtype.val, nd.map _ (fun _ _ h e => h (Subtype.ext e)), fun g => ?_,
      by rw [List.length_map, len]⟩
    exact ⟨fun h => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp h; exact a.property,
      fun h => List.mem_map.mpr ⟨⟨g, h⟩, all _, rfl⟩⟩

/-- An independent successful frame replay on any complete bases gives the
same order and subgroup, even when the generating lists differ. -/
theorem agree (v : Coverage.Verified D.graph c) {vs : List (Fin n)} {fs : List (Slot n)}
    (vertices : ∀ i, i ∈ vs) (flags : ∀ i, i ∈ fs) {S : List (Move n)} {r : Nat}
    (ok : A.check vs fs S = some r) :
    c.order = r ∧ ∀ g, Schreier.Generated (Glued.moves n) (F.generators v) g ↔
      Schreier.Generated (Glued.moves n) S g := by
  have a := F.exact v
  have b := A.check_exact vertices flags ok
  exact ⟨a.size.unique b.size, fun g => (a.iff A.subgroup g).trans (b.iff A.subgroup g).symm⟩

/-- Any of the glued verifier's characters can read the projected list. -/
theorem signed (v : Coverage.Verified D.graph c) (t : Move n) {χ : Move n → Bool}
    (mul : Glued.Character A.Fix χ) :
    Glued.Signed A.Fix t χ (Glued.reading (F.generators v) t χ) :=
  Glued.reading_exact A.subgroup (F.exact v) t mul

end Framing

/-- Forget which side of a cut each vertex belongs to. -/
def whole (M : Matching n) : Framing (quartic M) (Glued.whole M) where
  equiv :=
    { toFun t := ⟨toMove t, Glued.whole_iff.mpr (toMove_maps t)⟩
      inv g := ofMove (Glued.whole_iff.mp g.property) (carry_unmarked _)
      left t := Transport.ext (toMove_on t) (toMove_apply t)
      right _ := Subtype.ext (Move.ext (fun i => toMove_apply _ i)) }
  mul := toMove_trans

/-- The glued side predicate is true on the left. The graph convention has
colour 0 on the left, so the two choices induce the same allowed moves. -/
def sideColour (C : Glued.Side n) (v : Fin n) : Fin 2 := if C v then 0 else 1

@[simp] theorem initial_colour (n left : Nat) :
    sideColour (Glued.initial n left) = cut left := by
  funext v
  simp [sideColour, Glued.initial, cut]

theorem side_carry (C : Glued.Side n) (g : Move n) :
    carry g (sideColour C) = sideColour (Glued.moveSide g C) := rfl

theorem preserves_iff {C : Glued.Side n} {g : Move n} :
    carry g (sideColour C) = sideColour C ↔ Glued.Preserves C g := by
  rw [carry_iff, Glued.Preserves]
  apply forall_congr'
  intro v
  cases h : C v <;> cases j : C (g.on v) <;> simp [sideColour, h, j]

/-- The marked frame for an arbitrary ordered side, including one carried
to a non-prefix set of vertices. -/
def marked (M : Matching n) (C : Glued.Side n) :
    Framing (coloured M (sideColour C)) (Glued.marked M C) where
  equiv :=
    { toFun t := ⟨toMove t, Glued.marked_iff.mpr ⟨toMove_maps t, preserves_iff.mp (toMove_carry t)⟩⟩
      inv g := ofMove (Glued.marked_iff.mp g.property).1
        (preserves_iff.mpr (Glued.marked_iff.mp g.property).2)
      left t := Transport.ext (toMove_on t) (toMove_apply t)
      right _ := Subtype.ext (Move.ext (fun i => toMove_apply _ i)) }
  mul := toMove_trans

/-- The cut after the first `left` vertices, stated on the same coloured
diagram the sparse checker reads. No cast is needed. The two colourings
agree as functions, so the fields are those of `marked`. -/
def prefixFrame (M : Matching n) (left : Nat) :
    Framing (quartic M left) (Glued.marked M (Glued.initial n left)) where
  equiv :=
    { toFun t := ⟨toMove t, Glued.marked_iff.mpr ⟨toMove_maps t,
        preserves_iff.mp (by rw [initial_colour]; exact toMove_carry t)⟩⟩
      inv g := ofMove (Glued.marked_iff.mp g.property).1
        (by rw [← initial_colour]; exact preserves_iff.mpr (Glued.marked_iff.mp g.property).2)
      left t := Transport.ext (toMove_on t) (toMove_apply t)
      right _ := Subtype.ext (Move.ext (fun i => toMove_apply _ i)) }
  mul := toMove_trans

/-- The prefix frame projects every transport to the same move as the
frame for the equal side colouring. -/
theorem prefixFrame_project (M : Matching n) (left : Nat)
    (t : Transport (quartic M left) (quartic M left)) :
    (prefixFrame M left).project t = toMove t := rfl

/-- The order and subgroup, including agreement with any independently
accepted frame chain. The bases may contain repeats but must cover both sorts. -/
structure FrameResult (A : Glued.Frame n) (S : List (Move n)) (order : Nat) : Prop where
  group : Glued.Exact (Glued.moves n) A.Fix S order
  agree : ∀ {vs fs T r}, (∀ i, i ∈ vs) → (∀ i, i ∈ fs) → A.check vs fs T = some r →
    order = r ∧ ∀ g, Schreier.Generated (Glued.moves n) S g ↔
      Schreier.Generated (Glued.moves n) T g

theorem Framing.result (F : Framing D A) (v : Coverage.Verified D.graph c) :
    FrameResult A (F.generators v) c.order :=
  ⟨F.exact v, fun vs fs ok => F.agree v vs fs ok⟩

/-- Starting with the caller's literal word, project each submitted generator
onto its original slots. Colour zero is the ordered prefix. -/
theorem prefix_result {w : Array Nat} {left : Nat} (ok : checkQuartic n left w c) :
    left ≤ n ∧ ∃ M : Matching n, mateWord M = w ∧
      ∃ v : Coverage.Verified (quartic M left).graph c,
        FrameResult (Glued.marked M (Glued.initial n left))
          ((checkedGenerators v).map toMove) c.order := by
  obtain ⟨le, M, eq, v, _⟩ := quartic_exact ok
  exact ⟨le, M, eq, v, (prefixFrame M left).result v⟩

/-- With every vertex on side zero the very same projection gives the
unmarked group, including exchanges of the two former sides. -/
theorem whole_result {w : Array Nat} (ok : checkQuartic n n w c) :
    ∃ M : Matching n, mateWord M = w ∧
      ∃ v : Coverage.Verified (quartic M).graph c,
        FrameResult (Glued.whole M) ((checkedGenerators v).map toMove) c.order := by
  obtain ⟨_, M, eq, v, _⟩ := quartic_exact ok
  exact ⟨M, eq, v, (whole M).result v⟩

end Canon.FlagIncidence
