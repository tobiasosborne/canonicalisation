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

/-! The two skeletons and the three possible rooted Wick pairings.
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

section Ward
open Lean.Grind.Semiring
variable {R : Type} [Lean.Grind.Ring R]

def bracket (H A : R) := H*A - A*H

/-- A longitudinal insertion immediately before V. H is the scalar plane wave.
    The background Dirac operator D need not commute with the other insertions. -/
theorem contracted_vertex (D S H V : R) (left : S*D = 1) (right : D*S = 1)
    (scalar : H*V = V*H) : S * bracket D H * S * V = bracket H (S*V) := by
  unfold bracket
  calc S * (D*H - H*D) * S * V
    _ = S*D*(H*(S*V)) - S*H*(D*S)*V := by grind
    _ = H*(S*V) - S*V*H := by rw [left, right, one_mul, mul_one, mul_assoc S H, scalar,
                                          ← mul_assoc S V H]

def chain : List R → R
  | [] => 1
  | v::vs => v * chain vs

def insertions (H : R) : List R → R
  | [] => 0
  | v::vs => bracket H v * chain vs + v * insertions H vs

theorem telescoping (H : R) (vs : List R) :
    insertions H vs = bracket H (chain vs) := by
  induction vs with
  | nil => simp only [insertions, bracket, chain, one_mul, mul_one]; grind
  | cons v vs ih =>
    rw [insertions, ih, chain]
    unfold bracket
    grind

theorem longitudinal_zero (T : R → Rat)
    (cyclic : ∀ a b, T (a*b) = T (b*a)) (linear : ∀ a b, T (a-b) = T a - T b)
    (H : R) (vs : List R) : T (insertions H vs) = 0 := by
  rw [telescoping, bracket, linear, cyclic H]
  grind

end Ward

/-! A second projection, for six insertions. Each row corresponds to a cycle
    partition, with the representative chosen in the positive orientation. -/
def denom6 (d : Rat) := denom4 d*(d+3)*(d+4)
def num222 (d : Rat) := -64*(d^2+d+9)
def num24 (d : Rat) := -16*(d^2-5*d+6)
def num6 (d : Rat) := -4*(d^2-17*d)

/-- Exact polynomial check of all three Cramer numerators, before division. -/
theorem projection6_polynomial (d : Rat) :
    let a := num222 d
    let b := num24 d
    let c := num6 d
    let u := 2*d^5-5*d^4+20*d^3-25*d^2+8*d
    let v := 5*d^4-10*d^3+10*d^2-5*d
    let s := d^6-3*d^5+15*d^4-25*d^3+44*d^2-32*d
    let t := d^6-3*d^5+55*d^4-105*d^3+124*d^2-72*d
    let w := d^6-3*d^5+35*d^4-65*d^3+84*d^2-52*d
    s*a + 12*u*b + 32*v*c = -64*denom6 d ∧
    u*a + t*b + 8*u*c = -16*denom6 d ∧
    v*a + 3*u*b + w*c = -4*denom6 d := by
  simp only [num222, num24, num6, denom6, denom4]
  grind


/-! A coefficient of tan is determined by lower coefficients through t'=1+t².
    This proof only uses the formal Riccati equation. -/
def squareCoeff (t : Nat → Rat) (n : Nat) : Rat :=
  ((List.range (n+1)).map fun j => t j * t (n-j)).sum

def Tangent (t : Nat → Rat) : Prop :=
  t 0 = 0 ∧ ∀ n : Nat, ((n:Rat)+1) * t (n+1) =
    (if n=0 then 1 else 0) + squareCoeff t n

theorem tangent_unique {t u : Nat → Rat} (ht : Tangent t) (hu : Tangent u) : t = u := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [ht.1, hu.1]
    | succ k =>
      have he : squareCoeff t k = squareCoeff u k := by
        unfold squareCoeff
        congr 1
        apply List.map_congr_left
        intro j hj
        have hj' := List.mem_range.mp hj
        rw [ih j hj', ih (k-j) (by omega)]
      have ht' := ht.2 k
      have hu' := hu.2 k
      have pos : (k : Rat) + 1 ≠ 0 := by grind
      grind

/-! Cancellation of the total derivative in one phase step. The two sides of
    the tensor product are grouped into blocks A and B. Use ordinary partial
    derivatives D and E in one of the oriented physical planes. -/
section Boundary
variable {R : Type} [Lean.Grind.Ring R]

theorem mixed_zero (D E : R → R) (T : R → Rat)
    (ibpD : ∀ a b, T (D a*b) = -T (a*D b))
    (ibpE : ∀ a b, T (E a*b) = -T (a*E b))
    (commute : ∀ b, D (E b) = E (D b)) (a b : R) :
    T (D a*E b) - T (E a*D b) = 0 := by
  rw [ibpD, ibpE, commute]
  grind

/-- Move the first gamma past an arbitrary word. Pairings are listed in
    order with alternating signs, and the final term is cyclically movable. -/
def antiTerms (metric : R → R) : List R → R
  | [] => 0
  | v::vs => 2 * metric v * chain vs - v * antiTerms metric vs

theorem clifford_move (a : R) (metric : R → R)
    (vs : List R) (anti : ∀ b ∈ vs, a*b + b*a = 2 * metric b) :
    a * chain vs = antiTerms metric vs +
      (if vs.length%2=0 then chain vs*a else -(chain vs*a)) := by
  induction vs with
  | nil =>
    simp only [chain, antiTerms, List.length_nil]
    grind
  | cons b vs ih =>
    rw [chain, antiTerms, List.length_cons]
    specialize ih (fun v hv => anti v (List.mem_cons_of_mem _ hv))
    have first : a*b = 2*metric b - b*a := by have := anti b (by simp); grind
    rw [← Lean.Grind.Semiring.mul_assoc, first]
    calc (2 * metric b - b * a) * chain vs
      _ = 2 * metric b * chain vs - b*(a*chain vs) := by grind
      _ = _ := by
        rw [ih]
        split <;> split <;> first | omega | grind

theorem clifford_trace (T : R → Rat) (linear : ∀ a b, T (a+b) = T a + T b)
    (neg : ∀ a, T (-a) = -T a) (cyclic : ∀ a b, T (a*b) = T (b*a))
    (a : R) (metric : R → R) (vs : List R) (anti : ∀ b ∈ vs, a*b + b*a = 2*metric b)
    (odd : vs.length%2=1) : 2*T (a * chain vs) = T (antiTerms metric vs) := by
  have move := congrArg T (clifford_move a metric vs anti)
  simp only [odd, Nat.one_ne_zero, ↓reduceIte, linear, neg] at move
  have := cyclic a (chain vs)
  grind

end Boundary

/-! Partial-contraction recurrence at eight J nodes. Each equation uses only
    the two deleted delta edges. The right side is the six-node numerator
    multiplied by the ratio of common denominators and by -4 or -1. -/
theorem projection8_polynomial (d : Rat) :
    let a := 256*d^4+1536*d^3+7424*d^2+6144*d+11520
    let b := 64*d^4+896*d^2-960*d
    let c := 16*d^4-192*d^3-256*d^2-1488*d-1440
    let e := 16*d^4-96*d^3+944*d^2+2976*d+2880
    let f := 4*d^4-120*d^3-4*d^2+120*d
    let q := d*(d-1)*(d+5)*(d+6)
    let t := d^2-d
    let u := 2*d-1
    (t+12)*a + 12*u*b + 96*c = -4*q*num222 d ∧
    (t+20)*b + 8*u*c + 4*u*e + 64*f = -4*q*num24 d ∧
    (t+24)*c + 12*e + 12*u*f = -4*q*num6 d ∧
    u*b + 24*c + (t+12)*e + 8*u*f = -q*num24 d ∧
    3*b + 2*u*c + u*e + (t+24)*f = -q*num6 d := by
  simp only [num222, num24, num6]
  grind

/-- Prefix accumulator for scaled phase derivatives. The inner denominator
    product runs from start+1 up to start+length. -/
def multiplier (start : Nat) : Nat → Rat
  | 0 => 1
  | k+1 => (-1/(2*((start : Rat)+1))) * multiplier (start+1) k

theorem multiplier_shift (s k : Nat) :
    multiplier s (k+1) = -multiplier s k / (2*((s:Rat)+(k:Rat)+1)) := by
  induction k generalizing s with
  | zero => simp [multiplier, Rat.add_zero]
  | succ k ih =>
    rw [multiplier, multiplier.eq_2 s k, ih]
    have same : ((s+1:Nat):Rat)+(k:Rat)+1 = (s:Rat)+((k+1:Nat):Rat)+1 := by grind
    rw [same]
    simp only [Rat.div_def]
    grind

theorem multiplier_weight (k : Nat) : multiplier 0 k = weight k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [multiplier_shift, ih, weight]; simp [Rat.zero_add]

section Horner
variable {X : Type} [Add X] [SMul Rat X]

def horner (Q : X → X) (v : Nat → X) (start : Nat) : Nat → X
  | 0 => v start
  | k+1 => v start + (-1/(2*((start:Rat)+1))) • Q (horner Q v (start+1) k)

def expanded (Q : X → X) (v : Nat → X) (start : Nat) : Nat → X
  | 0 => v start
  | k+1 => expanded Q v start k +
       multiplier start (k+1) • repeated Q (k+1) (v (start+k+1))

/-- The Horner table equals the finite derivative sum.
    v i denotes the coefficient at order N-i of the unphased trace. -/
theorem horner_exact (Q : X → X) (v : Nat → X)
    (add : ∀ a b, Q (a+b) = Q a + Q b)
    (linear : ∀ (r : Rat) x, Q (r • x) = r • Q x)
    (dist : ∀ (r : Rat) (x y : X), r • (x+y) = r • x + r • y)
    (comp : ∀ (r t : Rat) (x : X), r • t • x = (r*t) • x)
    (assoc : ∀ (x y z : X), x + (y + z) = (x+y)+z)
    (start length : Nat) : horner Q v start length = expanded Q v start length := by
  have step (k s : Nat) : expanded Q v s (k+1) =
      v s + (-1/(2*((s:Rat)+1))) • Q (expanded Q v (s+1) k) := by
    induction k generalizing s with
    | zero =>
      rw [expanded, expanded, expanded, multiplier, multiplier, Rat.mul_one, repeated, repeated]
    | succ k ih =>
      rw [expanded, ih, expanded.eq_2 Q v (s+1) k, add, linear, dist, comp,
          assoc, multiplier.eq_2 s (k+1), repeated]
      rw [show s+1+k+1=s+(k+1)+1 by omega]
  induction length generalizing start with
  | zero => rfl
  | succ k ih => rw [horner, ih, step]

end Horner

/-- The first adjacent JSON numerator has a simple zero at d = 4.
    A Laurent residue can turn it into a finite term. -/
theorem first_row_evanescent (ε : Rat) :
    let d := 4-2*ε
    (-512 + 384*d - 64*d^2) = 256*ε*(1-ε) ∧
    -2*d + d^2 + d^3 = d*(d-1)*(d+2) := by
  simp only
  grind

/-- Finite part of an evanescent coefficient times a simple pole, in the
    truncated formal product. The analytic input is supplied by the caller. -/
theorem shifted_finite (c₀ c₁ pole finite : Rat) :
    c₀*finite + c₁*pole = c₀*finite ↔ c₁ = 0 ∨ pole = 0 := by
  rw [← Rat.mul_eq_zero]
  grind

/-- Polynomial identity in the scalar heat equation. h is the active width,
    u and v are the spectator and physical squared momenta respectively.
    The left side is minus the proposed kernel's logarithmic derivative. -/
theorem scalar_heat (w h u v : Rat) :
    u + (1+w^2*h^2)*v - 2*w^2*h =
      (u+v) + w^2/4 * (-8*h + 4*h^2*v) := by
  grind

/-- The same identity for an active plane. The Laplacian term is
    proportional to the rank, the amplitude is sec(ws) in place of sec². -/
theorem scalar_heat_plane (w h u v : Rat) :
    u + (1+w^2*h^2)*v - w^2*h =
      (u+v) + w^2/4 * (-4*h + 4*h^2*v) := by
  grind

/-- One plane has B² = -1, so exp(θB) = cos θ + B sin θ, and sec θ times
    this is 1 + tan θ B. There is no term quadratic in the tangent. -/
theorem spin_plane {X : Type} [Lean.Grind.CommRing X] (B c s r t : X)
    (sec : r*c = 1) (tan : t = r*s) : r*(c+s*B) = 1+t*B := by
  grind

/-- Moments of four J's of rank two. The spinor trace does not enter, and the
    factors d-2 and d-3 of the rank-four denominator are absent. -/
def planeDenom (d : Rat) := d*(d-1)*(d+1)*(d+2)

theorem plane_moments (d : Rat) :
    g22 d*4 + 4*g24 d*2 = 2^2*planeDenom d ∧
    g24 d*4 + g22 d*2 = 2*planeDenom d := by
  unfold g22 g24 planeDenom
  grind

/-- With the rank-four moments in the same equations the answer differs. -/
theorem plane_moments_need_rank (d : Rat) (ok : planeDenom d ≠ 0) :
    ¬ (g22 d*4 + 4*g24 d*2 = 4^2*planeDenom d) := by
  rw [(plane_moments d).1]
  grind

end Background
