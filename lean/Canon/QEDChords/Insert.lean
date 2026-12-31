import Canon.QEDChords.Inverse

/-!
# Inserting an edge into a decoration

Separate the two fresh tips and extend the old matching by their transposition.
For an external edge the other vertices stay in increasing order.
-/

namespace Canon.QEDChords
open CycleSymmetry (Bij)
open QuarticCounts (Matching)
open QEDCounts (both last)

variable {n p : Nat} {X Y : Type}

/-- Make room at position i. -/
def skip (i : Fin (n+1)) (v : Fin n) : Fin (n+1) :=
  if v.val < i.val then v.castSucc else v.succ

theorem skip_lt (i : Fin (n+1)) {v w : Fin n} : skip i v < skip i w ↔ v < w := by
  unfold skip
  split <;> split <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] <;> omega

private def gap (i : Fin (n+1)) : Bij (Option (Fin n)) (Fin (n+1)) where
  toFun x := x.elim i (skip i)
  inv v := if h : v.val < i.val then some ⟨v.val, by omega⟩
           else if h : i.val < v.val then some ⟨v.val-1, by omega⟩ else none
  left x := by
    cases x with
    | none => simp
    | some v =>
      simp only [Option.elim_some, skip]
      split <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> split
      · rfl
      · omega
      · omega
      · split
        · rfl
        · omega
  right v := by
    split
    · simp [skip, *]
    · split
      · simp only [Option.elim_some, skip]
        split <;> apply Fin.ext <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
      · change i = v; omega

theorem skip_inj (i : Fin (n+1)) {v w : Fin n} (e : skip i v = skip i w) : v = w :=
  Option.some.inj ((gap i).inj (x := some v) (y := some w) e)

theorem skip_cases (i v : Fin (n+1)) : v = i ∨ ∃ w, v = skip i w := by
  have eq := ((gap i).right v).symm
  cases h : (gap i).inv v with
  | none => rw [h] at eq; exact .inl eq
  | some w => rw [h] at eq; exact .inr ⟨_, eq⟩

private def extend (e : Bij (X ⊕ Bool) Y) (m : Matching X) : Matching Y :=
  let v : Matching (X ⊕ Bool) :=
    { mate := Sum.map m.mate (!·)
      invol := by rintro (x | b) <;> simp [m.invol]
      free := by rintro (x | b) <;> simp [m.free] }
  v.map e

private theorem old (e : Bij (X ⊕ Bool) Y) (m : Matching X) (x : X) :
    (extend e m).mate (e (.inl x)) = e (.inl (m.mate x)) := by
  simp [extend, Matching.map, e.left]

private theorem fresh (e : Bij (X ⊕ Bool) Y) (m : Matching X) :
    (extend e m).mate (e (.inr false)) = e (.inr true) := by
  simp [extend, Matching.map, e.left]

private theorem extend_inj (e : Bij (X ⊕ Bool) Y) {m k : Matching X}
    (eq : extend e m = extend e k) : m = k := by
  refine Matching.ext fun x => Sum.inl.inj (e.inj ?_)
  rw [← old, ← old, eq]

private def outer : Bij (Tip n p ⊕ Bool) (Option (Fin n) ⊕ Option (Fin p)) where
  toFun
    | .inl x => Sum.map some some x
    | .inr false => .inr none
    | .inr true => .inl none
  inv
    | .inl (some v) => .inl (.inl v)
    | .inr (some j) => .inl (.inr j)
    | .inr none => .inr false
    | .inl none => .inr true
  left := by rintro ((v | j) | (_ | _)) <;> rfl
  right := by rintro ((_ | v) | (_ | j)) <;> rfl

private def outerAt (i : Fin (n+1)) (p : Nat) : Bij (Tip n p ⊕ Bool) (Tip (n+1) (p+1)) :=
  outer.trans (both (gap i) (last p).symm)

private theorem addLabel_fresh (i : Fin (n+1)) (d : Decoration n p) :
    (extend (outerAt i p) d.val).mate (.inr (Fin.last p)) = .inl i :=
  fresh (outerAt i p) _

/-- Add the last external label at a specified circle position. -/
def addLabel (i : Fin (n+1)) (d : Decoration n p) : Decoration (n+1) (p+1) :=
  ⟨extend (outerAt i p) d.val, by
    intro j k
    induction j using Fin.lastCases with
    | last => rw [addLabel_fresh]; simp
    | cast j =>
      change (extend (outerAt i p) d.val).mate (outerAt i p (.inl (.inr j))) ≠ _
      rw [old]
      cases h : d.val.mate (.inr j) with
      | inl v => exact nofun
      | inr l => exact absurd h (d.property _ _)⟩

theorem addLabel_mate (i : Fin (n+1)) (d : Decoration n p) (v : Fin n) :
    (addLabel i d).val.mate (.inl (skip i v)) =
      Sum.map (skip i) Fin.castSucc (d.val.mate (.inl v)) := by
  refine (old (outerAt i p) d.val (.inl v)).trans ?_
  cases d.val.mate (.inl v) <;> rfl

theorem addLabel_at (i : Fin (n+1)) (d : Decoration n p) :
    (addLabel i d).val.mate (.inl i) = .inr (Fin.last p) :=
  QEDCounts.mate_back (addLabel_fresh i d)

theorem addLabel_inj {i j : Fin (n+1)} {d e : Decoration n p} (eq : addLabel i d = addLabel j e) :
    i = j ∧ d = e := by
  have a : (addLabel i d).val.mate (.inr (Fin.last p)) = .inl i := addLabel_fresh i d
  rw [eq] at a
  have ij := Sum.inl.inj ((addLabel_fresh j e).symm.trans a)
  subst j
  exact ⟨rfl, Subtype.ext (extend_inj (outerAt i p) (congrArg Subtype.val eq))⟩

private def inner : Bij (Tip n 0 ⊕ Bool) (Option (Option (Fin n)) ⊕ Fin 0) where
  toFun
    | .inl (.inl v) => .inl (some (some v))
    | .inl (.inr j) => .inr j
    | .inr false => .inl none
    | .inr true => .inl (some none)
  inv
    | .inl (some (some v)) => .inl (.inl v)
    | .inr j => .inl (.inr j)
    | .inl none => .inr false
    | .inl (some none) => .inr true
  left := by rintro ((v | j) | (_ | _)) <;> rfl
  right := by rintro ((_ | (_ | v)) | j) <;> rfl

private def innerAt (i : Fin (n+1)) : Bij (Tip n 0 ⊕ Bool) (Tip (n+2) 0) :=
  inner.trans (both ((QEDCounts.some' (gap i)).trans (last (n+1)).symm) (Bij.refl _))

/-- With no labels left, pair the last vertex with any earlier one. -/
def addChord (i : Fin (n+1)) (d : Decoration n 0) : Decoration (n+2) 0 :=
  ⟨extend (innerAt i) d.val, fun j => j.elim0⟩

theorem addChord_at (i : Fin (n+1)) (d : Decoration n 0) :
    (addChord i d).val.mate (.inl (Fin.last (n+1))) = .inl i.castSucc :=
  fresh (innerAt i) _

theorem addChord_inj {i j : Fin (n+1)} {d e : Decoration n 0} (eq : addChord i d = addChord j e) :
    i = j ∧ d = e := by
  have a := addChord_at i d
  rw [eq, addChord_at] at a
  have ij : j = i := Fin.castSucc_inj.mp (Sum.inl.inj a)
  subst j
  exact ⟨rfl, Subtype.ext (extend_inj (innerAt i) (congrArg Subtype.val eq))⟩

end Canon.QEDChords
