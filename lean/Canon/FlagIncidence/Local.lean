import Canon.FlagIncidence.Glued

/-!
# Frames on just the slots of a standalone piece

No surrounding matching is required. Fill the missing mates by fixed
points for the frame. Mark those same slots for its kernel check.
-/

namespace Canon.FlagIncidence.Local

open QuarticCheck Sparse

variable {n : Nat} {D : Diagram 2 n (4 * n)} {w : Array Nat}

/-- A missing mate is a fixed point in the frame and only there. -/
def wire (D : Diagram 2 n (4 * n)) (i : Slot n) : Slot n := (D.mate i).getD i

theorem fixed_iff (i : Slot n) : wire D i = i ↔ D.mate i = none := by
  cases h : D.mate i with
  | none => simp [wire, h]
  | some j =>
    have ne : j ≠ i := fun e => D.distinct i (e ▸ h)
    simp [wire, h, ne]

def frame (D : Diagram 2 n (4 * n)) (pin : Bool) : Glued.Frame n where
  wire := wire D
  twice i := by
    cases h : D.mate i with
    | none => simp [wire, h]
    | some j => simp [wire, h, D.reciprocal i j h]
  colour _ := 0
  pin i := pin && (D.mate i).isNone

theorem fix_iff (g : Move n) (pin : Bool) :
    (frame D pin).Fix g ↔
      (∀ i, D.mate (g i) = (D.mate i).map (fun j => g j)) ∧
      (pin = true → ∀ i, D.mate i = none → g i = i) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun p i hi => h.pin i (by simp [frame, p, hi])⟩
    have e : wire D (g i) = g (wire D i) := h.wire i
    cases hi : D.mate i with
    | none =>
      rw [(fixed_iff i).mpr hi] at e
      exact (fixed_iff _).mp e
    | some j =>
      have ne : wire D (g i) ≠ g i :=
        fun q => by
          have := (fixed_iff _).mp (g.inj (e.symm.trans q))
          rw [hi] at this
          contradiction
      cases he : D.mate (g i) with
      | none => exact (ne ((fixed_iff _).mpr he)).elim
      | some k => simp only [wire, hi, he, Option.getD_some] at e; exact congrArg some e
  · rintro ⟨mates, pins⟩
    refine ⟨fun i => ?_, fun _ => rfl, fun i h => ?_⟩
    · change wire D (g i) = g (wire D i)
      rw [wire, wire, mates]
      cases D.mate i <;> rfl
    · simp only [frame, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      exact pins h.1 i h.2

variable (read : readPiece n w = some D)

private theorem block (t : Transport D D) (i : Slot n) (owner : D.owner = vertex) :
    vertex (t.flag i) = vertex (t.flag (slot (vertex i) 0)) := by
  rw [← owner, t.owner, t.owner, owner, vertex_slot]

def move (read : readPiece n w = some D) (t : Transport D D) : Move n where
  push := tab t.flag
  pull := tab t.flag.inv
  pull_push i := by simp [t.flag.left]
  push_pull i := by simp [t.flag.right]
  push_block i := by rw [tab_apply, tab_apply]; exact block t i (readPiece_iff.mp read).2.2.1
  pull_block i := by rw [tab_apply, tab_apply]; exact block t.symm i (readPiece_iff.mp read).2.2.1

theorem move_apply (t : Transport D D) (i : Slot n) : move read t i = t.flag i := tab_apply _ _

def free (read : readPiece n w = some D) : Framing D (frame D false) where
  equiv :=
    { toFun t := ⟨move read t, (fix_iff _ _).mpr ⟨fun i => by
        simp only [move_apply]; exact t.mate i, fun bad => nomatch bad⟩⟩
      inv g :=
        { vertex := ⟨g.val.on, g.val.inv.on, g.val.on_inv_on, g.val.on_on_inv⟩
          flag := ⟨fun i => g.val i, fun i => g.val.inv i, g.val.inv_apply_apply, g.val.apply_inv_apply⟩
          vertices _ := by simp [(readPiece_iff.mp read).1, cut]
          flags _ := by simp [(readPiece_iff.mp read).2.1]
          owner i := by rw [(readPiece_iff.mp read).2.2.1]; exact g.val.vertex_apply i
          mate := ((fix_iff _ _).mp g.property).1 }
      left t := by
        apply Transport.ext _ (move_apply read t)
        intro v
        change (move read t).on v = t.vertex v
        rw [Move.on, move_apply, ← (readPiece_iff.mp read).2.2.1, t.owner,
          (readPiece_iff.mp read).2.2.1, vertex_slot]
      right _ := Subtype.ext (Move.ext (move_apply read _)) }
  mul a b := by
    apply Move.ext
    intro i
    change move read (a.trans b) i = (move read b).mul (move read a) i
    rw [Move.mul_apply, move_apply, move_apply, move_apply]
    rfl

theorem pin_iff (t : Transport D D) : (frame D true).Fix (move read t) ↔ t.FixesBoundary := by
  rw [fix_iff, t.fixesBoundary_iff]
  simp only [move_apply, t.mate, eq_self, implies_true, true_and, true_implies]

private theorem forget_pin {g : Move n} (p : (frame D true).Fix g) : (frame D false).Fix g :=
  (fix_iff _ _).mpr ⟨((fix_iff _ _).mp p).1, fun bad => nomatch bad⟩

def pinned (read : readPiece n w = some D) : Framing D.pin (frame D true) where
  equiv := (pinBij D D).trans
    { toFun t := ⟨move read t.val, (pin_iff read t.val).mpr t.property⟩
      inv g := by
        have h := forget_pin g.property
        let u := (free read).equiv.inv ⟨g.val, h⟩
        have e : move read u = g.val := congrArg Subtype.val ((free read).equiv.right ⟨g.val, h⟩)
        exact ⟨u, (pin_iff read u).mp (e.symm ▸ g.property)⟩
      left t := Subtype.ext ((free read).equiv.left t.val)
      right g := by
        have eq := congrArg Subtype.val ((free read).equiv.right ⟨g.val, forget_pin g.property⟩)
        exact Subtype.ext eq }
  mul a b := (free read).mul a.unpin b.unpin

/-- The caller can replay either group on exactly the local slots, even
without a gluing or any information on the opposite side. -/
theorem result {c d : Coverage.Certificate} (ok : checkPiece n w c d) :
    ∃ D, ∃ read : readPiece n w = some D,
      ∃ (v : Coverage.Verified D.graph c) (u : Coverage.Verified D.pin.graph d),
        FrameResult (frame D false) ((checkedGenerators v).map (move read)) c.order ∧
        FrameResult (frame D true) ((checkedGenerators u).map (fun t => move read t.unpin)) d.order := by
  obtain ⟨D, read, v, u, _⟩ := piece_exact ok
  exact ⟨D, read, v, u, (free read).result v, (pinned read).result u⟩

end Canon.FlagIncidence.Local
