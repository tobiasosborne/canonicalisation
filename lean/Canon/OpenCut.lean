import Std

/-!
# Wirings with typed legs, and the symmetries that preserve a cut

A wiring sends each port to its mate or to the type of the leg attached to
it. Leg names are absent. `legs_extend_iff` shows that they carry no further
choice. `cut_symmetry_iff` identifies the symmetries of a glued wiring that
preserve both sides with pairs of symmetries that agree along the cut.
-/

namespace Canon.Open

universe u v w

variable {P P' : Type u} {T : Type v} {E E' : Type w}

/-- `π` preserves internal wires and the type at every open port. -/
def Symmetry (mate : P → P ⊕ T) (π : P → P) : Prop :=
  ∀ p, mate (π p) = (mate p).map π id

/-! ## Named legs -/

/-- Named legs with their types, at distinct ports of a named wiring. -/
structure Named (mate : P → P ⊕ E) (leg : E → P) : Prop where
  at_leg : ∀ e, mate (leg e) = .inr e
  only : ∀ p e, mate p = .inr e → p = leg e

/-- Replace each leg by its type. -/
def coloured (mate : P → P ⊕ E) (colour : E → T) (p : P) : P ⊕ T := (mate p).map id colour

variable {mate : P → P ⊕ E} {leg : E → P} {colour : E → T} {π : P → P}

/-- A map of ports determines the map of legs. -/
theorem legs_unique (N : Named mate leg) {σ τ : E → E}
    (hσ : ∀ p, mate (π p) = (mate p).map π σ) (hτ : ∀ p, mate (π p) = (mate p).map π τ) :
    σ = τ := by
  funext e
  have h := (hσ (leg e)).symm.trans (hτ (leg e))
  rw [N.at_leg] at h
  exact Sum.inr.inj h

/-- A map of ports preserves the typed wiring exactly when it extends to a
type-preserving map of the named legs. Together with `legs_unique`, this
removes all exchanges of legs from the search. -/
theorem legs_extend_iff (N : Named mate leg) :
    (∃ σ : E → E, (∀ p, mate (π p) = (mate p).map π σ) ∧ ∀ e, colour (σ e) = colour e) ↔
      Symmetry (coloured mate colour) π := by
  constructor
  · rintro ⟨σ, hσ, types⟩ p
    simp only [coloured, hσ]
    cases mate p with
    | inl q => rfl
    | inr e => exact congrArg Sum.inr (types e)
  · intro h
    have image (e : E) : ∃ e', mate (π (leg e)) = .inr e' ∧ colour e' = colour e := by
      have he := h (leg e)
      simp only [coloured, N.at_leg] at he
      cases hm : mate (π (leg e)) with
      | inl q => rw [hm] at he; cases he
      | inr e' => rw [hm] at he; exact ⟨e', rfl, Sum.inr.inj he⟩
    refine ⟨fun e => (image e).choose, fun p => ?_, fun e => (image e).choose_spec.2⟩
    cases hp : mate p with
    | inl q =>
      have := h p
      simp only [coloured, hp] at this
      cases hm : mate (π p) with
      | inl r => rw [hm] at this; exact congrArg Sum.inl (Sum.inl.inj this)
      | inr e => rw [hm] at this; cases this
    | inr e =>
      rw [N.only p e hp]
      exact (image e).choose_spec.1

/-! ## Gluing two wirings -/

/-- Pairs of open ports joined by a cut. Unmatched open ports stay open. -/
structure Cut (mate : P → P ⊕ T) (mate' : P' → P' ⊕ T) where
  right : P → Option P'
  left : P' → Option P
  partner : ∀ p p', right p = some p' ↔ left p' = some p
  open_left : ∀ p p', right p = some p' → ∃ t, mate p = .inr t
  open_right : ∀ p p', left p' = some p → ∃ t, mate' p' = .inr t

variable {m : P → P ⊕ T} {m' : P' → P' ⊕ T} {π' : P' → P'}

/-- The glued wiring on the disjoint union of the ports. -/
def Cut.glue (C : Cut m m') : P ⊕ P' → (P ⊕ P') ⊕ T
  | .inl p => match C.right p with
    | some p' => .inl (.inr p')
    | none => (m p).map .inl id
  | .inr p' => match C.left p' with
    | some p => .inl (.inl p)
    | none => (m' p').map .inr id

/-- Two maps agree along the cut. -/
def Cut.Agrees (C : Cut m m') (π : P → P) (π' : P' → P') : Prop :=
  (∀ p, C.right (π p) = (C.right p).map π') ∧ ∀ p', C.left (π' p') = (C.left p').map π

/-- A symmetry of a glued wiring that preserves the sides restricts to the two
pieces and to the cut. The converse assembles such a pair. Port types enter
because the glued wiring no longer records the types at the cut. -/
theorem cut_symmetry_iff (C : Cut m m') (type : P → T) (type' : P' → T)
    (typed : ∀ p t, m p = .inr t → t = type p) (typed' : ∀ p t, m' p = .inr t → t = type' p)
    (keep : ∀ p, type (π p) = type p) (keep' : ∀ p, type' (π' p) = type' p) :
    Symmetry C.glue (Sum.map π π') ↔
      Symmetry m π ∧ Symmetry m' π' ∧ C.Agrees π π' := by
  constructor
  · intro h
    have cross : ∀ p, C.right (π p) = (C.right p).map π' := by
      intro p
      have hp := h (.inl p)
      simp only [Sum.map_inl, Cut.glue] at hp
      cases e : C.right p with
      | some q =>
        simp only [e] at hp
        cases e' : C.right (π p) with
        | some r => simp only [e'] at hp; simpa using hp
        | none => simp only [e'] at hp; cases hm : m (π p) <;> simp [hm] at hp
      | none =>
        cases e' : C.right (π p) with
        | none => rfl
        | some r => simp only [e, e'] at hp; cases hm : m p <;> simp [hm] at hp
    have cross' : ∀ p', C.left (π' p') = (C.left p').map π := by
      intro p
      have hp := h (.inr p)
      simp only [Sum.map_inr, Cut.glue] at hp
      cases e : C.left p with
      | some q =>
        simp only [e] at hp
        cases e' : C.left (π' p) with
        | some r => simp only [e'] at hp; simpa using hp
        | none => simp only [e'] at hp; cases hm : m' (π' p) <;> simp [hm] at hp
      | none =>
        cases e' : C.left (π' p) with
        | none => rfl
        | some r => simp only [e, e'] at hp; cases hm : m' p <;> simp [hm] at hp
    refine ⟨fun p => ?_, fun p => ?_, cross, cross'⟩
    · cases e : C.right p with
      | some q =>
        obtain ⟨t, ht⟩ := C.open_left p q e
        have e' : C.right (π p) = some (π' q) := by rw [cross, e]; rfl
        obtain ⟨s, hs⟩ := C.open_left _ _ e'
        rw [ht, hs, typed _ _ ht, typed _ _ hs, keep]
        rfl
      | none =>
        have e' : C.right (π p) = none := by rw [cross, e]; rfl
        have hp := h (.inl p)
        simp only [Sum.map_inl, Cut.glue, e, e'] at hp
        cases hm : m p <;> cases hn : m (π p) <;> simp_all
    · cases e : C.left p with
      | some q =>
        obtain ⟨t, ht⟩ := C.open_right q p e
        have e' : C.left (π' p) = some (π q) := by rw [cross', e]; rfl
        obtain ⟨s, hs⟩ := C.open_right _ _ e'
        rw [ht, hs, typed' _ _ ht, typed' _ _ hs, keep']
        rfl
      | none =>
        have e' : C.left (π' p) = none := by rw [cross', e]; rfl
        have hp := h (.inr p)
        simp only [Sum.map_inr, Cut.glue, e, e'] at hp
        cases hm : m' p <;> cases hn : m' (π' p) <;> simp_all
  · rintro ⟨h, h', cross, cross'⟩ p
    cases p with
    | inl p =>
      simp only [Sum.map_inl, Cut.glue, cross]
      cases e : C.right p with
      | some q => rfl
      | none =>
        simp only [Option.map_none, h p]
        cases m p <;> rfl
    | inr p =>
      simp only [Sum.map_inr, Cut.glue, cross']
      cases e : C.left p with
      | some q => rfl
      | none =>
        simp only [Option.map_none, h' p]
        cases m' p <;> rfl

/-- A map preserves the sides exactly when it is a pair of maps. -/
theorem preserves_sides_iff (g : P ⊕ P' → P ⊕ P') :
    ((∀ p, (g (.inl p)).isLeft) ∧ ∀ p', (g (.inr p')).isRight) ↔
      ∃ (π : P → P) (π' : P' → P'), g = Sum.map π π' := by
  constructor
  · rintro ⟨hl, hr⟩
    have left (p : P) : ∃ q, g (.inl p) = .inl q := Sum.isLeft_iff.mp (hl p)
    have right (p : P') : ∃ q, g (.inr p) = .inr q := Sum.isRight_iff.mp (hr p)
    refine ⟨fun p => (left p).choose, fun p => (right p).choose, ?_⟩
    funext p
    cases p with
    | inl p => exact (left p).choose_spec
    | inr p => exact (right p).choose_spec
  · rintro ⟨π, π', rfl⟩
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Agreement along the cut, expressed on the legs. Here `f` lists the glued
pairs of legs, and `σ`, `σ'` are the induced maps of legs. -/
theorem agrees_iff (C : Cut m m') {leg : E → P} {leg' : E' → P'} {f : E → Option E'}
    {f' : E' → Option E} {σ : E → E} {σ' : E' → E'}
    (inj : Function.Injective leg) (inj' : Function.Injective leg')
    (glued : ∀ e, C.right (leg e) = (f e).map leg')
    (glued' : ∀ e', C.left (leg' e') = (f' e').map leg)
    (hσ : ∀ e, π (leg e) = leg (σ e)) (hσ' : ∀ e', π' (leg' e') = leg' (σ' e'))
    (far : ∀ p, (∀ e, p ≠ leg e) → C.right p = none ∧ C.right (π p) = none)
    (far' : ∀ p', (∀ e', p' ≠ leg' e') → C.left p' = none ∧ C.left (π' p') = none) :
    C.Agrees π π' ↔ (∀ e, f (σ e) = (f e).map σ') ∧ ∀ e', f' (σ' e') = (f' e').map σ := by
  constructor
  · rintro ⟨h, h'⟩
    constructor
    · intro e
      have he := h (leg e)
      rw [hσ, glued, glued] at he
      cases h₁ : f (σ e) <;> cases h₂ : f e <;> simp_all
      exact inj' he
    · intro e
      have he := h' (leg' e)
      rw [hσ', glued', glued'] at he
      cases h₁ : f' (σ' e) <;> cases h₂ : f' e <;> simp_all
      exact inj he
  · rintro ⟨h, h'⟩
    constructor
    · intro p
      by_cases hp : ∃ e, p = leg e
      · obtain ⟨e, rfl⟩ := hp
        rw [hσ, glued, glued, h]
        cases f e <;> simp [hσ']
      · obtain ⟨a, b⟩ := far p fun e he => hp ⟨e, he⟩
        rw [a, b]; rfl
    · intro p
      by_cases hp : ∃ e, p = leg' e
      · obtain ⟨e, rfl⟩ := hp
        rw [hσ', glued', glued', h']
        cases f' e <;> simp [hσ]
      · obtain ⟨a, b⟩ := far' p fun e he => hp ⟨e, he⟩
        rw [a, b]; rfl

namespace Examples

/-- One vertex with three legs of a single type. -/
def vertex (_ : Fin 3) : Fin 3 ⊕ Unit := .inr ()

def theta : Cut vertex vertex where
  right := some
  left := some
  partner _ _ := by simp [eq_comm]
  open_left _ _ _ := ⟨(), rfl⟩
  open_right _ _ _ := ⟨(), rfl⟩

def exchange : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 := Sum.swap

/-- Exchanging the two vertices preserves the glued graph and moves the cut's
sides. The marked group is therefore a proper subgroup. -/
theorem unmarked_symmetry :
    Symmetry theta.glue exchange ∧ ¬ ∃ π π', exchange = Sum.map π π' := by
  refine ⟨by rintro (_ | _) <;> rfl, ?_⟩
  rintro ⟨π, π', h⟩
  exact absurd (congrFun h (.inl 0)) (by simp [exchange])

end Examples

end Canon.Open
