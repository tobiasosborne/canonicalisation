import Std

/-! Clifford recursions for an ordered directed circle. Scalars in matrix
products are represented by central elements. No γ₅ identity is used. -/
set_option autoImplicit false
namespace Labelled
open Lean.Grind.Semiring
variable {R : Type} [Lean.Grind.Ring R]

/-- Extended Euclidean generators v = i γ(v) M and p = i γ(p) M,
where M² = 1. This identity includes the vertex i. -/
theorem massive_site (v p M : R) (mm : M*M = 1) (mp : M*p = -p*M) :
    (v*M)*(M+p*M) = v*(1-p) := by
  calc
    _ = v*(M*M) + v*(M*p)*M := by grind
    _ = _ := by rw [mm, mp, mul_assoc v, mul_assoc (-p), mm]; grind

def chain : List R → R
  | [] => 1
  | v::w => v * chain w

/-- Anticommuting the first slash through the remaining list. -/
def contractions (c : R → R) : List R → R
  | [] => 0
  | v::w => c v * chain w - v * contractions c w

theorem across (A : R) (c : R → R) (w : List R)
    (ac : ∀ v ∈ w, A*v = 2*c v - v*A) :
    A * chain w = 2*contractions c w + (-1:R)^w.length * (chain w*A) := by
  induction w with
  | nil => simp only [chain, contractions, List.length_nil, pow_zero]; grind
  | cons v w ih =>
    have split : (2*c v - v*A)*chain w = 2*c v*chain w - v*(A*chain w) := by grind
    rw [chain, ← mul_assoc, ac v (by simp), split, ih (fun x hx => ac x (by simp [hx])),
      contractions, List.length_cons, pow_succ]
    have central (n : Nat) : v * ((-1:R)^n) = ((-1:R)^n) * v := by
      induction n with
      | zero => rw [pow_zero]; grind
      | succ n h => rw [pow_succ, ← mul_assoc, h]; grind
    rw [left_distrib v, ← mul_assoc v ((-1:R)^_), central]
    grind

variable {K : Type} [Lean.Grind.CommRing K]

/-- Cyclic closure turns the open recurrence into the Pfaffian trace.
Only cancellation of a factor two in the trace codomain is needed. -/
theorem close_trace (tr : R → K) (linear : ∀ a b, tr (a+b) = tr a + tr b)
    (cancel : ∀ a b : K, a+a = b+b → a = b) (cyclic : ∀ a b, tr (a*b) = tr (b*a)) (A : R) (c : R → R)
    (w : List R) (ac : ∀ v ∈ w, A*v = 2*c v - v*A) (odd : (-1:R)^w.length = -1) :
    tr (A * chain w) = tr (contractions c w) := by
  have eq : A*chain w + chain w*A = contractions c w + contractions c w := by
    rw [across A c w ac, odd]
    grind
  have h := congrArg tr eq
  rw [linear, linear, cyclic A] at h
  rw [cyclic A]
  exact cancel _ _ h

/-- Extract the alternating sum from the operator recurrence. -/
def pairSum (tr : R → K) (c : R → R) (pre : R) : List R → K
  | [] => 0
  | v::w => tr (pre*c v*chain w) - pairSum tr c (pre*v) w

theorem trace_pairs (tr : R → K) (sub : ∀ a b, tr (a-b) = tr a - tr b)
    (c : R → R) (pre : R) (w : List R) :
    tr (pre*contractions c w) = pairSum tr c pre w := by
  induction w generalizing pre with
  | nil =>
    have h := sub 0 0
    have z : (0:R) - 0 = 0 := by grind
    rw [z] at h
    rw [contractions, mul_zero, pairSum]
    grind
  | cons v w ih =>
    have eq : pre*contractions c (v::w) =
        pre*c v*chain w - (pre*v)*contractions c w := by rw [contractions]; grind
    rw [eq, sub, pairSum, ih]

/-- The diagonal sandwich contribution and a contraction at each slot,
with the projected slash moved to the end of the remaining word. -/
def crossed (P : R → R) : List R → R
  | [] => 0
  | v::w => chain w * P v - v * crossed P w

def sandwich (gamma : R) (c : R → R) (w : List R) :=
  contractions c w * gamma

theorem one_axis (A : R) (c : R → R)
    (w : List R) (central : ∀ a ∈ w, ∀ b, c a * b = b * c a) :
    sandwich A c w = crossed (fun v => c v * A) w := by
  unfold sandwich
  induction w with
  | nil => rw [contractions, crossed]; grind
  | cons v w ih =>
    rw [contractions, crossed, central v (by simp), ← ih (fun a ha => central a (by simp [ha]))]
    grind

theorem crossed_add (P Q : R → R) (w : List R) :
    crossed (fun v => P v + Q v) w = crossed P w + crossed Q w := by
  induction w with
  | nil => simp only [crossed]; grind
  | cons v w ih => simp only [crossed, ih]; grind

theorem sandwich_step (A : R) (c : R → R) (w : List R)
    (ac : ∀ v ∈ w, A*v = 2*c v - v*A) (unit : A*A = 1)
    (central : ∀ a ∈ w, ∀ b, c a * b = b * c a) :
    A*chain w*A = 2*crossed (fun v => c v*A) w + (-1:R)^w.length*chain w := by
  rw [across A c w ac, ← one_axis A c w central, sandwich]
  have h : chain w*A*A = chain w := by rw [mul_assoc, unit, mul_one]
  rw [right_distrib, mul_assoc 2, mul_assoc ((-1:R)^_), h]

/-- The projection kills the mass axis, unlike the identity on the
extended Clifford space. -/
theorem project_mass (P : R → R) (M p : R)
    (sum : P (M+p) = P M + P p) (aux : P M = 0) (live : P p = p) :
    P (M+p) = (M+p)-M := by rw [sum, aux, live]; grind

/-- Finite version of the photon sum. Each list entry contains the slash
and scalar pairing of a physical axis, before continuation in d. -/
abbrev Axis (R : Type) := R × (R → R)

def projector : List (Axis R) → R → R
  | [], _ => 0
  | a::axes, v => a.2 v * a.1 + projector axes v

def sumAxes (w : List R) : List (Axis R) → R
  | [] => 0
  | a::axes => a.1*chain w*a.1 + sumAxes w axes

def dim : List (Axis R) → R
  | [] => 0
  | _::axes => 1 + dim axes

theorem photon_sum (w : List R) (axes : List (Axis R))
    (ok : ∀ a ∈ axes, (∀ v ∈ w, a.1*v = 2*a.2 v - v*a.1) ∧
      a.1*a.1 = 1 ∧ ∀ v ∈ w, ∀ b, a.2 v * b = b * a.2 v) :
    sumAxes w axes = 2*crossed (projector axes) w +
      dim axes * ((-1:R)^w.length*chain w) := by
  induction axes with
  | nil =>
    have zero : crossed (fun _ : R => (0:R)) w = 0 := by
      clear ok
      induction w with
      | nil => rfl
      | cons v w ih =>
        rw [crossed, ih]
        grind
    rw [sumAxes, dim, show projector ([] : List (Axis R)) = fun _ => 0 from rfl, zero]
    grind
  | cons a axes ih =>
    obtain ⟨ac,u,c⟩ := ok a (by simp)
    have h : projector (a::axes) = fun v => a.2 v * a.1 + projector axes v := rfl
    rw [sumAxes, sandwich_step _ _ _ ac u c, ih (fun b hb => ok b (by simp [hb])),
      h, crossed_add, dim]
    grind

end Labelled
