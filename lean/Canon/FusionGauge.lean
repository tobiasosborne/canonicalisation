import Canon.Torus

/-!
Gauge classification on a fixed support. Regard the group of nonzero
field elements as an additive abelian group P. Integer linear combinations
then stand for Laurent monomials. Divisibility is *not* assumed.
-/

namespace Canon.FusionGauge
open Lean.Grind Torus
variable {R C P : Type} [IntModule P]

/-- Every vertex factor is invertible, so zeros are fixed and other
coordinates are translated. -/
def rescale (v : P) : Option P → Option P := Option.map (· + v)

theorem support (v : P) (x : Option P) : rescale v x = none ↔ x = none := by
  cases x <;> simp [rescale]

theorem reversible (v : P) (x : Option P) : rescale (-v) (rescale v x) = x := by
  cases x <;> simp [rescale]
  grind

/-- A square-class obstruction requires even weights at *all* vertices. -/
theorem square_obstruction (rs : List R) (cs : List C) (D : Matrix R C)
    (b : R → P) (z : R → Int) (half : C → Int)
    (weight : ∀ j, dot rs z (fun i => D i j) = 2 * half j)
    (nonsquare : ¬∃ y, (2:Int) • y = dot rs z b) :
    ¬∃ x, Torus.apply cs D x = b := by
  rintro ⟨x,rfl⟩
  apply nonsquare
  refine ⟨dot cs half x, ?_⟩
  rw [transpose, funext weight]
  clear nonsquare
  induction cs with
  | nil => simp [IntModule.zsmul_zero]
  | cons j js ih =>
    simp only [dot_cons, IntModule.mul_zsmul, IntModule.zsmul_add]
    rw [ih]

variable [DecidableEq R] {cs : List C} {D : Matrix R C}

/-- Certificate semantics for a diagonalisation. The basis gives every
gauge. Its column for pivot i occurs there with degree nᵢ and nowhere else.
Rows without a column are invariant monomials. -/
structure Diagonal (P : Type) [IntModule P] (cs : List C) (D : Matrix R C) where
  edits : List (Edit R)
  basis : (C → P) → (C → P)
  onto : Function.Surjective basis
  col : R → Option C
  owner : C → Option R
  unique : ∀ i j, col i = some j → owner j = some i
  degree : R → Int
  diagonal : ∀ v i, transform edits (Torus.apply cs D (basis v)) i =
    match col i with
    | none => 0
    | some j => degree i • v j

namespace Diagonal

variable (d : Diagonal P cs D)

def Meets (b : R → P) (i : R) : Prop :=
  match d.col i with
  | none => transform d.edits b i = 0
  | some _ => ∃ s, d.degree i • s = transform d.edits b i

theorem equivalence (b : R → P) :
    (∃ x, Torus.apply cs D x = b) ↔ ∀ i, d.Meets b i := by
  constructor
  · rintro ⟨x,rfl⟩ i
    obtain ⟨v,rfl⟩ := d.onto x
    unfold Meets
    rw [d.diagonal]
    cases d.col i with
    | none => rfl
    | some j => exact ⟨v j,rfl⟩
  · intro h
    have root (i : R) : ∃ s : P, ∀ j, d.col i = some j →
        d.degree i • s = transform d.edits b i := by
      have hi := h i
      unfold Meets at hi
      cases eq : d.col i with
      | none => exact ⟨0, by simp⟩
      | some j =>
        rw [eq] at hi
        obtain ⟨s,hs⟩ := hi
        exact ⟨s,fun _ _ => hs⟩
    let v := fun j => match d.owner j with
      | none => (0 : P)
      | some i => Classical.choose (root i)
    refine ⟨d.basis v, ?_⟩
    apply Torus.injective d.edits
    funext i
    rw [d.diagonal]
    cases eq : d.col i with
    | none =>
      have hi := h i
      unfold Meets at hi
      rw [eq] at hi
      exact Eq.symm hi
    | some j =>
      simp only [v, d.unique i j eq]
      exact Classical.choose_spec (root i) j eq

/-- A normal form means that each pivot monomial equals one. -/
def Fixed (a : R → P) := ∀ i j, d.col i = some j → transform d.edits a i = 0

theorem fixed_unique {a b : R → P} (fa : d.Fixed a) (fb : d.Fixed b)
    (gauge : ∃ x, Torus.apply cs D x = fun i => b i - a i) : a = b := by
  apply Torus.injective d.edits
  funext i
  have h := (d.equivalence _).mp gauge i
  unfold Meets at h
  cases eq : d.col i with
  | none =>
    rw [eq, transform_sub] at h
    change transform d.edits b i - transform d.edits a i = 0 at h
    grind
  | some j => rw [fa i j eq, fb i j eq]

theorem stabiliser (v : C → P) :
    Torus.apply cs D (d.basis v) = (fun _ => 0) ↔
      ∀ i j, d.col i = some j → d.degree i • v j = 0 := by
  have zero : transform (P := P) d.edits (fun _ => 0) = fun _ => 0 := by
    have h := transform_sub d.edits (fun _ => (0:P)) (fun _ => (0:P))
    simp only [Lean.Grind.AddCommGroup.sub_self] at h
    exact h
  constructor
  · intro h i j hj
    have hi := d.diagonal v i
    rw [h, zero, hj] at hi
    exact hi.symm
  · intro h
    apply Torus.injective d.edits
    funext i
    rw [d.diagonal, zero]
    cases eq : d.col i with
    | none => rfl
    | some j => exact h i j eq

end Diagonal

end Canon.FusionGauge
