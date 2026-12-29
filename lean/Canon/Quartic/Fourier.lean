import Std

/-!
The local curvature module over the rationals. We write a + b ω as (a,b)
with 1 + ω + ω² = 0. No complex analysis or rounding is involved.
-/
namespace Canon.Quartic

@[ext] structure K where
  a : Rat
  b : Rat
  deriving DecidableEq, Repr, Inhabited

namespace K

instance : Zero K := ⟨⟨0, 0⟩⟩
instance : One K := ⟨⟨1, 0⟩⟩
instance : Add K := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg K := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul K := ⟨fun x y =>
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

def scale (r : Rat) (x : K) : K := ⟨r * x.a, r * x.b⟩
def bar (x : K) : K := ⟨x.a - x.b, -x.b⟩
def trace (x : K) : Rat := 2 * x.a - x.b
def w : K := ⟨0, 1⟩

@[simp] theorem zero_a : (0 : K).a = 0 := rfl
@[simp] theorem zero_b : (0 : K).b = 0 := rfl
@[simp] theorem one_a : (1 : K).a = 1 := rfl
@[simp] theorem one_b : (1 : K).b = 0 := rfl
@[simp] theorem neg_a (x : K) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : K) : (-x).b = -x.b := rfl
@[simp] theorem add_a (x y : K) : (x+y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : K) : (x+y).b = x.b + y.b := rfl
@[simp] theorem mul_a (x y : K) : (x*y).a = x.a*y.a - x.b*y.b := rfl
@[simp] theorem mul_b (x y : K) : (x*y).b = x.a*y.b + x.b*y.a - x.b*y.b := rfl

macro "coordinates" : tactic =>
  `(tactic| (apply K.ext <;> simp [scale, bar, trace, w] <;> grind))

theorem bar_bar (x : K) : bar (bar x) = x := by coordinates
theorem bar_mul (x y : K) : bar (x * y) = bar x * bar y := by coordinates
theorem mul_assoc (x y z : K) : x * (y * z) = x * y * z := by coordinates
theorem mul_comm (x y : K) : x * y = y * x := by coordinates
@[simp] theorem one_mul (x : K) : 1 * x = x := by coordinates
@[simp] theorem mul_zero (x : K) : x * 0 = 0 := by coordinates

end K

abbrev Phase := Bool × Fin 3

def unit (p : Phase) : K :=
  let x : K := if p.2 = 0 then 1 else if p.2 = 1 then K.w else ⟨-1, -1⟩
  if p.1 then -x else x

def compose (p q : Phase) : Phase := (p.1 ^^ q.1, p.2 + q.2)
def inverse (p : Phase) : Phase := (p.1, -p.2)

theorem one_unit : unit (false, 0) = 1 := rfl
theorem unit_compose : ∀ p q, unit (compose p q) = unit p * unit q := by
  simp only [Prod.forall]
  decide +kernel
theorem unit_inverse : ∀ p, unit (inverse p) * unit p = 1 := by
  simp only [Prod.forall]
  decide +kernel

theorem unit_cancel (p : Phase) {x y : K} (h : unit p * x = unit p * y) : x = y := by
  have e := congrArg (unit (inverse p) * ·) h
  simpa only [K.mul_assoc, unit_inverse, K.one_mul] using e

private theorem fixed_zero (p : Phase) (h : p ≠ (false, 0)) {z : K}
    (e : unit p * z = z) : z = 0 := by
  obtain ⟨b, i⟩ := p
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases' with rfl | rfl | rfl <;> cases b <;>
    simp +decide [unit, K.w, K.ext_iff] at h e ⊢ <;> grind

/-- Distinct labels of one frequency force its value to vanish. -/
theorem collision {p q : Phase} (hne : p ≠ q) {z : K}
    (eq : unit p * z = unit q * z) : z = 0 := by
  have diff : ∀ a b, compose (inverse b) a = (false, 0) → a = b := by
    simp only [Prod.forall]
    decide +kernel
  apply fixed_zero (compose (inverse q) p) (fun h => hne (diff _ _ h))
  rw [unit_compose, ← K.mul_assoc, eq, K.mul_assoc, unit_inverse, K.one_mul]

section Fourier
open K

/-- A Bianchi-compatible triple is determined by its first two entries. -/
def third (a b : K) : K := -(a + b)

theorem bianchi_iff (a b c : K) : a + b + c = 0 ↔ c = third a b := by
  simp [K.ext_iff, third]
  grind

/-- Coefficients of E₊ and E₋ in the inverse transform of a local functional. -/
def plus (a b : K) := scale (1/3) (a + bar w * b + w * third a b)
def minus (a b : K) := scale (1/3) (a + w * b + bar w * third a b)

theorem forward_inverse (a b : K) :
    plus a b + minus a b = a ∧
    w * plus a b + bar w * minus a b = b ∧
    bar w * plus a b + w * minus a b = third a b := by
  unfold plus minus third
  exact ⟨by coordinates, by coordinates, by coordinates⟩

theorem inverse_forward (x y : K) :
    plus (x+y) (w*x + bar w*y) = x ∧ minus (x+y) (w*x + bar w*y) = y := by
  unfold plus minus third
  exact ⟨by coordinates, by coordinates⟩

/-- Images of two binary pairing generators under a signed affine move. -/
def localImage (p : Phase) (j : Fin 3) (x y : K) : K :=
  let a := p.2 + if p.1 then -j else j
  let z := unit (false, a) * x + unit (false, -a) * y
  if p.1 then -z else z

/-- The two Fourier frequencies swap under an odd local permutation. -/
def localStep (p : Phase) (s : Bool) : Bool × Phase :=
  let t := s ^^ p.1
  (t, p.1, if t then -p.2 else p.2)

def moved (p : Phase) (s : Bool) (x y : K) : K :=
  unit (localStep p s).2 * if (localStep p s).1 then y else x

theorem intertwines (p : Phase) (j : Fin 3) (x y : K) :
    localImage p j x y = unit (false, j) * moved p false x y +
        unit (false, -j) * moved p true x y := by
  obtain ⟨b,i⟩ := p
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> cases b <;>
    simp +decide [localImage, moved, unit] <;> coordinates

/-- Rational descent on an orbit fixed by conjugation. -/
def multiplier (eta : Phase) : K :=
  let μ := unit (false, -eta.2)
  if eta.1 then μ * ⟨1, 2⟩ else μ

def coordinate (eta : Phase) (z : K) : Rat := (z * unit (false, eta.2)).a

theorem descent (eta : Phase) (z : K) :
    (z = unit eta * bar z ↔ z = scale (coordinate eta z) (multiplier eta)) ∧
    ∀ q, coordinate eta (scale q (multiplier eta)) = q := by
  obtain ⟨b,i⟩ := eta
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> cases b <;>
    simp +decide [coordinate, multiplier, unit, K.ext_iff, scale, bar, w] <;> grind

/-- The conjugate pair contributes two rational directions. -/
theorem pair_descent (z : K) :
    scale z.a 1 + scale z.b w = z ∧
    scale z.a 1 + scale z.b (bar w) = bar z := by
  exact ⟨by coordinates, by coordinates⟩

theorem trace_expansion (z : K) : z + bar z = ⟨trace z, 0⟩ := by coordinates

end Fourier
end Canon.Quartic
