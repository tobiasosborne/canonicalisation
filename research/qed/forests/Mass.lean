import Slots

/-! Exact order-two reduction on an arbitrary core, including prepared
two-loop parents. d and q are the first and divided second derivative. -/
namespace Forests

variable {α R : Type} [Lean.Grind.Ring R]
open Lean.Grind.Semiring

structure Jet (R : Type) where
  bare : R
  d : R
  q : R

/-- B x is the original vertex times its outgoing propagator P x.
A mass derivative puts a second P there. At divided order two one
may put both extra copies at one site, or one at each of two sites. -/
def jet (B P : α → R) : List α → Jet R
  | [] => ⟨1,0,0⟩
  | x::xs =>
    let t := jet B P xs
    ⟨B x * t.bare,
     B x * P x * t.bare + B x * t.d,
     B x * P x * P x * t.bare + B x * P x * t.d + B x * t.q⟩

private theorem coeff_zero (T : α → Nat → R) (x : α) (xs : List α) :
    coeff T (x::xs) 0 = T x 0 * coeff T xs 0 := by
  rw [coeff]
  change T x 0 * coeff T xs 0 + 0 = _
  grind

private theorem coeff_one (T : α → Nat → R) (x : α) (xs : List α) :
    coeff T (x::xs) 1 = T x 0 * coeff T xs 1 + T x 1 * coeff T xs 0 := by
  rw [coeff]
  change T x 0 * coeff T xs 1 + (T x 1 * coeff T xs 0 + 0) = _
  grind

private theorem coeff_two (T : α → Nat → R) (x : α) (xs : List α) :
    coeff T (x::xs) 2 = T x 0 * coeff T xs 2 +
      (T x 1 * coeff T xs 1 + T x 2 * coeff T xs 0) := by
  rw [coeff]
  change T x 0 * coeff T xs 2 +
    (T x 1 * coeff T xs 1 + (T x 2 * coeff T xs 0 + 0)) = _
  grind

def Central (c : R) : Prop := ∀ a, a*c = c*a

private theorem pull {c : R} (central : Central c) (a b : R) :
    a*(c*b) = c*(a*b) := by
  rw [← mul_assoc, central, mul_assoc]

/-- At fixed order there is either one prepared two-loop root,
or a disjoint pair of one-loop roots. No product of those two sums. -/
theorem mass_reduction (B P S V S₂ V₂ : α → R) (δ τ w : R)
    (cd : Central δ) (ct : Central τ)
    (vertex : ∀ x, V x = w)
    (line : ∀ x, S x = δ*P x - w)
    (parent : ∀ x, S₂ x + V₂ x = τ*P x + w*(δ*P x))
    (core : List α) :
    total (arrange core 0) (value B S V) = (jet B P core).bare ∧
    total (arrange core 1) (value B S V) = δ * (jet B P core).d ∧
    total (arrange core 2) (value B S V) +
      total (arrange core 1) (value B S₂ V₂) =
      τ * (jet B P core).d + δ * δ * (jet B P core).q := by
  simp only [transfer]
  have zero (s v : α → R) (xs : List α) :
      coeff (localCoeff B s v) xs 0 = (jet B P xs).bare := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [coeff_zero, ih]; rfl
  have local_zero (s v : α → R) (x : α) : localCoeff B s v x 0 = B x := rfl
  have one (x : α) :
      localCoeff B S V x 1 = δ*(B x*P x) := by
    simp only [localCoeff, pow_zero, line, vertex]
    rw [← pull cd]
    grind
  have two (x : α) :
      localCoeff B S V x 2 + localCoeff B S₂ V₂ x 1 =
        τ*(B x*P x) + δ*(δ*(B x*P x*P x)) := by
    simp only [localCoeff, pow_succ, pow_zero, line, vertex, parent]
    have h : B x * (δ*P x) * (δ*P x) = δ*(δ*(B x*P x*P x)) := by
      rw [pull cd, pull cd (B x), mul_assoc δ]
    calc
      _ = B x*(τ*P x) + B x*(δ*P x)*(δ*P x) := by grind
      _ = _ := by rw [pull ct, h]
  induction core with
  | nil => simp only [coeff, jet]; grind
  | cons x xs ih =>
    refine ⟨zero _ _ _, ?_, ?_⟩
    · rw [coeff_one, one, zero, ih.2.1, localCoeff, jet]
      rw [pull cd]
      grind
    · rw [coeff_two, coeff_one, zero, zero, one, ih.2.1, local_zero,
          local_zero]
      let t := jet B P xs
      calc
        _ = B x * (coeff (localCoeff B S V) xs 2 + coeff (localCoeff B S₂ V₂) xs 1) +
            (δ*(B x*P x))*(δ*t.d) +
            (localCoeff B S V x 2 + localCoeff B S₂ V₂ x 1)*t.bare := by
                unfold t
                grind
        _ = _ := by
          rw [ih.2.2, two, jet, left_distrib, pull ct, mul_assoc δ δ (jet B P xs).q,
              pull cd (B x), pull cd (B x),
              pull cd (δ*(B x*P x))]
          unfold t
          grind

end Forests
