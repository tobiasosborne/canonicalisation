import Std

/-! The two possible periods of the adjacent finite part. Rational
identities use x as a variable. Analytic integrals and expansions in
the proof in README.md are external. -/
set_option autoImplicit false
namespace Adjacent

/-- On row k (denominator power k+1), the log coefficient of the
lambda integral, with x^(-i-1) stripped off. -/
def logI : Nat → Nat → Rat
  | 0,i => (-1:Rat)^i
  | _+1,0 => 0
  | k+1,i+1 => ((i:Rat)+1) * logI k i / ((k:Rat)+1)

theorem logI_below (k i : Nat) (h : i < k) : logI k i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [logI,ih i (by omega)]
      grind

theorem logI_top (k : Nat) :
    logI k k = 1 ∧ logI k (k+1) = -((k:Rat)+1) ∧
    logI k (k+2) = ((k:Rat)+1)*((k:Rat)+2)/2 := by
  induction k with
  | zero => simp only [logI]; grind
  | succ k ih =>
    simp only [logI]
    rw [ih.1, ih.2.1, ih.2.2]
    have hn : (0:Rat) ≤ (k:Rat) := Rat.natCast_nonneg
    have ne : (k:Rat)+1 ≠ 0 := by grind
    grind

/-- At positive field degree m=k+1 the diagonal P₁ term vanishes.
The vector term Q₂ vanishes as well. These are all the surviving
weights after removing (-1)^m / x^(m+1). -/
theorem logarithms (k : Nat) (r : Rat) :
    let m := (k:Rat)+1
    4*logI k (k+1)/m = -4 ∧
    logI k (k+1)/m + 2*r*logI k (k+2)/(m*(m+1)) = r-1 := by
  have hn : (0:Rat) ≤ (k:Rat) := Rat.natCast_nonneg
  have ne : (k:Rat)+1 ≠ 0 := by grind
  have np : ((k:Rat)+1)*((k:Rat)+1+1) ≠ 0 := by
    rw [Ne, Rat.mul_eq_zero]
    grind
  dsimp
  rw [(logI_top k).2.1,(logI_top k).2.2]
  grind

/-- Formal geometric series obtained by solving (x+h)g=1. -/
def geom (r : Rat) : Nat → Rat
  | 0 => r
  | k+1 => -r * geom r k

theorem geom_exact (r : Rat) (k : Nat) : geom r k = (-1:Rat)^k*r^(k+1) := by
  induction k with
  | zero => simp only [geom,Rat.pow_zero]; grind
  | succ k ih =>
    rw [geom,ih,Rat.pow_succ,Rat.pow_succ r (k+1)]
    grind

theorem geom_equation (x r : Rat) (inv : x*r = 1) (k : Nat) :
    x*geom r 0 = 1 ∧ x*geom r (k+1)+geom r k = 0 := by
  rw [geom,geom]
  have := congrArg (fun u => u*geom r k) inv
  grind

/-- The coefficient of L² is the quadratic trace evaluated on the
three log coefficients. Multiply by x²(1+x)² to clear denominators.
U=1+1/(x+h). -/
theorem quadratic_log (x U : Rat) :
    let a := -4*x*U
    let d := -4*(1+x)
    let v := (1-x)*U
    (a+d+2*x*v)^2 - 2*(1+x)*(a*d+x*v*v) =
      ((2*x*x-2*x)*(1+x)^2+8*x*x*(1+x))*U*U -
      16*x*(1+x)^2*U + 16*(1+x)^2 := by
  dsimp
  grind

/-- After weighting, every term except g has h-degree at most one.
Here u=x+h, g=1/u, b=2-2/x+8/(1+x), r=1/x. -/
theorem weighted_log (u g b r : Rat) (inv : u*g = 1) :
    u*(b*(1+g)^2 - 16*r*(1+g) + 16*r*r) =
      b*g + u*(b-16*r+16*r*r) + 2*b-16*r := by
  have e : u*(1+g)^2 = u+2+g := by
    have := congrArg (fun t => t*g) inv
    grind
  have := congrArg (fun t => t*b) e
  have := congrArg (fun t => t*r) inv
  grind

/-- With the indicated geometric recurrence for the Taylor coefficients
of 1/(1+x), the residue of x^(-k-1)/(1+x) is forced for every k. -/
theorem sign_cancel (t : Nat → Rat) (start : t 0 = 1)
    (step : ∀ i, t (i+1) + t i = 0) (k : Nat) :
    (-1:Rat)^k * t k = 1 := by
  induction k with
  | zero => rw [Rat.pow_zero,start]; grind
  | succ k ih =>
    rw [Rat.pow_succ]
    have e : t (k+1) = -t k := by have := step k; grind
    rw [e]
    grind

/-- The only negative monomials besides the geometric term come
from 2 and -2/x. Neither contributes a residue at k≥2. -/
def squareResidue (t : Nat → Rat) (k : Nat) : Rat :=
  (-1:Rat)^k * ((if k = 0 then 2 else 0) + 8*t k)

theorem zeta_three (n : Nat) (hn : 2 ≤ n) (t : Nat → Rat)
    (start : t 0 = 1) (step : ∀ i, t (i+1) + t i = 0) :
    4^n * (2 * (2 * squareResidue t (2*n))) = (32:Rat)*4^n := by
  have e := sign_cancel t start step (2*n)
  have he : squareResidue t (2*n) = 8 := by
    simp only [squareResidue, ite_eq_right (show 2*n ≠ 0 by omega)]
    grind
  rw [he]
  grind

/-- For ζ(2) differentiate the quadratic trace with respect to L, then
replace L by its Taylor expansion. The inputs ca,cd,cv are x(x+h)
times the log coefficients, evaluated at x=0. Only cd survives. -/
def residueDerivative (h a d v : Rat) :=
  let x : Rat := 0
  let ca := -4*x*(1+x+h)
  let cd := -4*(1+x)*(x+h)
  let cv := (1-x)*(1+x+h)
  2*(a+d+2*x*v)*(ca+cd+2*x*cv) - 2*(1+x)*(ca*d+a*cd+2*x*v*cv)

theorem zeta_two (h a d v a' v' : Rat) :
    residueDerivative h a d v = -8*h*d ∧
    residueDerivative h a d v + residueDerivative (-h) a' d v' = 0 := by
  simp only [residueDerivative]
  grind

end Adjacent
