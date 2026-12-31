import Std

/-! Algebra used in the background-field generator. Analytic premises (cyclicity,
translation-invariant integration, and the formal inverse equation) are named
hypotheses. No convergence or integral evaluation is implicit here. -/

set_option autoImplicit false
namespace Background

/-! An arbitrary, possibly noncommutative, space of matrix-valued coefficients.
The recurrence is the differentiated resolvent of a first-order deformation.
The right hand side may itself be another resolvent with a vertex attached. -/
section Resolvent
open Lean.Grind.Semiring

variable {X : Type} [Lean.Grind.Ring X]

def solve (free : X) (deriv : X → X) (source : Nat → X) : Nat → X
  | 0 => free * source 0
  | n+1 => free * (source (n+1) - deriv (solve free deriv source n))

def InverseEquation (D : X) (L : X → X) (src x : Nat → X) : Prop :=
  D * x 0 = src 0 ∧ ∀ n, D * x (n+1) + L (x n) = src (n+1)

theorem solve_exact {D S : X} (right : D * S = 1) (L : X → X) (src : Nat → X) :
    InverseEquation D L src (solve S L src) := by
  constructor
  · rw [solve, ← mul_assoc, right, one_mul]
  · intro n
    rw [solve, ← mul_assoc, right, one_mul]
    grind

theorem solve_unique {D S : X} (left : S * D = 1) {L : X → X} {src x : Nat → X}
    (h : InverseEquation D L src x) : x = solve S L src := by
  funext n
  induction n with
  | zero =>
    rw [solve, ← h.1, ← mul_assoc, left, one_mul]
  | succ n ih =>
    rw [solve, ← ih, ← h.2 n]
    have cancel (a b : X) : a + b - b = a := by grind
    rw [cancel, ← mul_assoc, left, one_mul]

/-- Single contraction by the photon momentum between two operator inverses. -/
theorem ward_difference {D E S T : X} (l : S * D = 1) (r : E * T = 1) :
    S * (D - E) * T = T - S := by
  calc S * (D - E) * T
    _ = S * D * T - S * (E * T) := by grind
    _ = T - S := by rw [l, r, one_mul, mul_one]

/-- The order-two term used by the bounded B commutation rule. -/
theorem push_spin_two (B v jv jjv : X)
    (first : B*v = v*B + 2*jv) (second : B*jv = jv*B + 2*jjv) :
    B*B*v = v*B*B + 4*jv*B + 4*jjv := by
  rw [mul_assoc, first, left_distrib, ← mul_assoc, first]
  have commute : B * (2 * jv) = 2 * (B * jv) := by grind
  rw [commute, second]
  grind

/-- Two commuting unit bivectors in disjoint planes. -/
theorem spin_quadratic (u v : X) (hu : u*u = -1) (hv : v*v = -1) (hc : u*v = v*u) :
    (u+v)*(u+v) = -2 + 2*(u*v) := by
  rw [left_distrib, right_distrib, right_distrib, hu, hv, ← hc]
  grind

theorem spin_cubic (u v : X) (hu : u*u = -1) (hv : v*v = -1) (hc : u*v = v*u) :
    (u+v)*(u+v)*(u+v) = -4*(u+v) := by
  have sq : (u*v)*(u+v) = -v-u := by
    rw [left_distrib, mul_assoc, ← hc, ← mul_assoc, hu, mul_assoc, hv]
    grind
  rw [spin_quadratic u v hu hv hc, right_distrib, mul_assoc 2, sq]
  grind

end Resolvent

/-! Dropping the outer star product under integration. P and Q act on tensors
of four independent symbols. The mixed-total-derivative hypothesis follows by
integration by parts against the antisymmetric field. -/
section Phase

variable {X : Type}

def repeated (D : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => D (repeated D n x)

theorem repeated_commute (P Q : X → X) (comm : ∀ x, P (Q x) = Q (P x))
    (n : Nat) (x : X) : repeated P n (Q x) = Q (repeated P n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeated, ih, comm, repeated]

theorem repeated_swap (Q : X → X) (n : Nat) (x : X) :
    repeated Q n (Q x) = repeated Q (n+1) x :=
  repeated_commute Q Q (fun _ => rfl) n x

theorem paired_power (P Q : X → X) (integrate : X → Rat)
    (comm : ∀ x, P (Q x) = Q (P x))
    (boundary : ∀ x, integrate (P x) = integrate (Q x))
    (n : Nat) (x : X) : integrate (repeated P n x) = integrate (repeated Q n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [repeated, boundary, ← repeated_commute P Q comm, ih, repeated_swap]

def weight : Nat → Rat
  | 0 => 1
  | n+1 => -weight n / (2 * ((n:Rat) + 1))

def atOrder (P : X → X) (integrate : X → Rat) (coeff : Nat → X) (n : Nat) : Rat :=
  ((List.range (n+1)).map fun j =>
    weight j * integrate (repeated P j (coeff (n-j)))).sum

/-- All orders, including contributions where the symbols supply field powers. -/
theorem paired_series (P Q : X → X) (integrate : X → Rat)
    (comm : ∀ x, P (Q x) = Q (P x))
    (boundary : ∀ x, integrate (P x) = integrate (Q x))
    (coeff : Nat → X) (n : Nat) :
    atOrder P integrate coeff n = atOrder Q integrate coeff n := by
  unfold atOrder
  congr 1
  exact List.map_congr_left fun j _ => by rw [paired_power P Q integrate comm boundary]

theorem fourth_weights :
    (List.range 5).map weight = [1,-1/2,1/8,-1/48,1/384] := by decide +kernel

end Phase
end Background

namespace Background

/-! The two crossed terms and the three possible rooted Wick pairings.
A root at vertex 0 leaves exactly three choices of its partner. -/
inductive Wick
  | adjacent | crossed | nested
  deriving DecidableEq

def partner : Fin 3 → Wick
  | ⟨0,_⟩ => .adjacent
  | ⟨1,_⟩ => .crossed
  | ⟨2,_⟩ => .nested

theorem partner_bijective :
    (∀ i j, partner i = partner j → i = j) ∧ (∀ w, ∃ i, partner i = w) := by
  constructor
  · decide
  · intro w
    cases w <;> decide

theorem wick_sum (I : Wick → Rat) (cyclic : I .nested = I .adjacent) :
    ([0,1,2].map fun i => I (partner i)).sum = 2*I .adjacent + I .crossed := by
  change I .adjacent + (I .crossed + (I .nested + 0)) = _
  rw [cyclic]
  grind

/-- x = π² and y = 1/π² are formal units. S is the sum of the three traces.
    Each loop supplies y/16, e² = 4 x a. Scale and Gamma factors are external. -/
theorem loop_factors (x y a S : Rat) (unit : x*y = 1) :
    (4*x*a)/2 * (y/16)^2 * S = (-y/8)*a*(-S/16) ∧
    -((4*x*a)^2)/4 * (y/16)^3 * S = (-y/8)*a^2*(S/128) := by
  constructor <;> grind

/-- Polarisation of an n-th power of a symmetric quadratic form. Each new pair
    has two directions and can be put in any of the n+1 ordered slots. -/
def decorations : Nat → Nat
  | 0 => 1
  | n+1 => 2 * (n+1) * decorations n

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem polarisation_weight (n : Nat) : decorations n = 2^n * fact n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [decorations, ih, fact, Nat.pow_succ]
    grind

/-! Six inversions with no Gram determinant and no division by a momentum.
    The last three entries of Gram are twice the mixed scalar products. -/
structure Gram where
  pp : Rat
  qq : Rat
  rr : Rat
  pq : Rat
  pr : Rat
  qr : Rat
  deriving DecidableEq

structure Den where
  a : Rat
  b : Rat
  c : Rat
  t : Rat
  q : Rat
  r : Rat
  deriving DecidableEq

def family (g : Gram) : Den :=
  ⟨1+g.pp, 1+g.pp+g.qq+g.pq, 1+g.pp+g.rr+g.pr,
   1+g.pp+g.qq+g.rr+g.pq+g.pr+g.qr, g.qq, g.rr⟩

def recover (D : Den) : Gram :=
  ⟨D.a-1, D.q, D.r, D.b-D.a-D.q, D.c-D.a-D.r, D.t-D.b-D.c+D.a⟩

theorem recover_family (g : Gram) : recover (family g) = g := by
  cases g
  simp only [family, recover, Gram.mk.injEq]
  grind

theorem family_recover (D : Den) : family (recover D) = D := by
  cases D
  simp only [family, recover, Den.mk.injEq]
  grind

/-- Check the opposite corners, where subtracting q²+r² alone would be wrong. -/
theorem opposite_corners (g : Gram) :
    let D := family g
    2*g.pp+g.pq+g.pr = D.b+D.c-D.q-D.r-2 ∧
    2*g.pp+g.pq+g.pr+g.qr = D.a+D.t-D.q-D.r-2 := by
  simp only [family]
  grind

/-! Delta-pairing projection. d is symbolic in the identities below, represented
    by an arbitrary rational. No specialization to four occurs in the solver. -/
def g22 (d : Rat) := d^4-2*d^3+5*d^2-4*d
def g24 (d : Rat) := 2*d^3-3*d^2+d
def discr (d : Rat) := g22 d * g22 d - 4*g24 d * g24 d
def denom4 (d : Rat) := d*(d-1)*(d-2)*(d-3)*(d+1)*(d+2)
def num22 (d : Rat) := 16*(d^2-3*d+5)
def num4 (d : Rat) := 4*(d^2-9*d+8)

def normal4 (d x y : Rat) : Prop :=
  g22 d*x + 4*g24 d*y = 16 ∧ g24 d*x + g22 d*y = 4

theorem projection4_polynomial (d : Rat) :
    g22 d*num22 d + 4*g24 d*num4 d = 16*denom4 d ∧
    g24 d*num22 d + g22 d*num4 d = 4*denom4 d ∧
    discr d = d*(d-1)*denom4 d := by
  unfold discr g22 g24 num22 num4 denom4
  grind

theorem projection4_solves (d : Rat) (ok : denom4 d ≠ 0) :
    normal4 d (num22 d / denom4 d) (num4 d / denom4 d) := by
  obtain ⟨a,b,_⟩ := projection4_polynomial d
  have inv := Rat.inv_mul_cancel _ ok
  unfold normal4
  rw [Rat.div_def, Rat.div_def]
  constructor <;> grind

theorem projection4_unique {d x y u v : Rat} (ok : discr d ≠ 0)
    (one : normal4 d x y) (two : normal4 d u v) : x = u ∧ y = v := by
  obtain ⟨a,b⟩ := one
  obtain ⟨c,e⟩ := two
  have fst : discr d*(x-u) = 0 := by
    unfold discr
    grind
  have snd : discr d*(y-v) = 0 := by
    unfold discr
    grind
  rw [Rat.mul_eq_zero] at fst snd
  grind

theorem four_plane_variance (d : Rat) (ok : d*(d-1) ≠ 0) :
    d*(d-1)*(4/(d*(d-1))) = 4 := by
  rw [Rat.mul_comm, Rat.div_mul_cancel ok]

end Background
