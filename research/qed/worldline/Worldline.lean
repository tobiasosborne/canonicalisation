import Std

/-! Rational spinor worldline reductions. Analytic hypotheses are in README.md. -/
set_option autoImplicit false
namespace QED.Worldline

def last (m g g₀ f f₀ : Rat) : Rat :=
  (g₀-g)*(g-g₀+m*f₀) + f*f - f₀*f₀

/-- At the cut the sign of f can flip. Only its square occurs here. -/
theorem coincidence (m g₀ f₀ s f : Rat) (hf : f*f = (f₀+s)^2) :
    last m (g₀+s) g₀ f f₀ = (2-m)*s*f₀ := by
  unfold last
  grind

/-- Values at the paired eigenvalues. G is the even part of g, J = 1/H.
The equation for G² follows from cosh² - sinh² = 1. -/
theorem paired_trace (y c H J G g₀ : Rat) (inv : H*J=1)
    (gg : G^2=1-4*H*c+4*y^2*c^2) :
    let F := 1-2*y^2*c*J
    let atPlus := last 2 (g₀+G+2*y*c) g₀ (F-y*G*J) (-y*J)
    let atMinus := last 2 (-g₀+G-2*y*c) (-g₀) (F+y*G*J) (y*J)
    G^2-F^2 = -4*(H-y^2*J)*c*(1-y^2*c*J) ∧
    (atPlus + atMinus)/2 = 4*(H-y^2*J)*c*F := by
  simp only [last]
  constructor <;> grind

/-- Split the full three traces into coefficients of the active inverse
propagator I and the spectator inverse J. -/
theorem split (r h t G F L I J : Rat) :
    let A := r^2*(G^2-F^2)+r*L
    let B := r*(t*G-F)
    let D := 1-t^2
    (r*G+h*t)*(r*G*I+h*t*J) - (r*F+h)*(r*F*I+h*J) + r*L*I + h*D*J =
      I*(A+h*B) + J*(h*(B+D)-h^2*D) := by
  grind

/-- Simplified single-plane and equal-plane A including the determinant. -/
theorem active (H J c x : Rat) (inv : H*J=1) :
    let q := H-x*J
    let build := fun r => r^2*(-4*q*c*(1-x*c*J)) + r*(4*q*c*(1-2*x*c*J))
    H*build 2 = -8*(H^2-x)*c ∧
    H^2*build 4 = 16*(H^2-x)*c*(-3*H+2*x*c) := by
  constructor <;> grind

/-- Coefficient of k in the j=0 trace. P = H^m, L = H^(m-1)(H²-y²).
The last hypothesis is the coefficient version of y H' = H-H²+y². -/
theorem endpoint (r h P L n : Rat) (recH : r*L = (r-4*n)*P) :
    let d := r+h
    let A := 4*r*(1-r)*L
    let B := -2*r*(L+P)
    let D := 4*P
    A + 2*h*B + h*(1-h)*D = 4*(1-d)*(d-4*n)*P := by
  grind

/-- After the j=0 angular weight 2/2 and the common radial factor. -/
theorem residue (n u : Rat) :
    (-1/16)*4*(1-4)*(4-4*n)*u = -3*(n-1)*u := by grind

/-! Formal support at all field orders. A bivariate coefficient is indexed
by field-pair degree n and k degree p. -/
abbrev Series := Nat → Nat → Rat

def conv (a b : Series) (n p : Nat) : Rat :=
  ((List.range (n+1)).map fun i =>
    ((List.range (p+1)).map fun q => a i q * b (n-i) (p-q)).sum).sum

def layer (delta trace : Series) : Nat → Series
  | 0 => trace
  | j+1 => conv delta (layer delta trace j)

def Window (j n p : Nat) : Prop :=
  j ≤ n ∧ 1+2*j ≤ p ∧ p ≤ n+1+j

theorem sum_zero (f : Nat → Rat) (n : Nat) (zero : ∀ i, i ≤ n → f i = 0) :
    ((List.range (n+1)).map f).sum = 0 := by
  induction n with
  | zero => simp [zero, Rat.zero_add]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih (by grind)]
    simp [zero, Rat.zero_add]

/-- Divide a bivariate numerator by S(y²), S(0)=1, independently at
each k power. Only earlier rows are read. -/
def solve (s : Nat → Rat) (rhs : Series) (n p : Nat) : Rat :=
  rhs n p - ((List.range n).attach.map fun i =>
    s (n-i.val) * solve s rhs i.val p).sum
termination_by n
decreasing_by exact List.mem_range.mp i.property

def Equation (s : Nat → Rat) (rhs q : Series) : Prop :=
  ∀ n p, q n p + ((List.range n).map fun i => s (n-i)*q i p).sum = rhs n p

theorem solve_iff (s : Nat → Rat) (rhs q : Series) :
    Equation s rhs q ↔ q = solve s rhs := by
  have yes : Equation s rhs (solve s rhs) := by
    intro n p
    rw [solve]
    simp [Rat.sub_add_cancel]
  constructor
  · intro h
    funext n p
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have lower : (List.range n).map (fun i => s (n-i)*q i p) =
          (List.range n).map (fun i => s (n-i)*solve s rhs i p) :=
        List.map_congr_left (fun i hi => by rw [ih i (List.mem_range.mp hi)])
      have eq := h n p
      rw [lower, ← yes n p] at eq
      exact Rat.add_right_cancel _ eq
  · rintro rfl
    exact yes

/-- Apply to rhs = k S - (cosh y - cosh(ty))/(2 y²).
Its constant and linear k terms vanish before division. -/
theorem displacement_support (s : Nat → Rat) (rhs : Series)
    (source : ∀ i p, rhs i p ≠ 0 → 2 ≤ p ∧ p ≤ i+1)
    (n p : Nat) (nz : solve s rhs n p ≠ 0) : 1 ≤ n ∧ 2 ≤ p ∧ p ≤ n+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Classical.byContradiction
    intro bad
    have rhs0 : rhs n p = 0 := by
      by_cases good : rhs n p = 0
      · exact good
      have := source n p good
      omega
    have lower : ((List.range n).map fun i => s (n-i)*solve s rhs i p).sum = 0 := by
      cases n with
      | zero => rfl
      | succ k =>
        apply sum_zero
        intro i hi
        by_cases l : solve s rhs i p = 0
        · rw [l, Rat.mul_zero]
        have := ih i (by omega) l
        omega
    have eq := (solve_iff s rhs _).mpr rfl n p
    rw [lower, Rat.add_zero, rhs0] at eq
    exact nz eq

theorem layer_support (delta trace : Series)
    (hd : ∀ i q, delta i q ≠ 0 → 1 ≤ i ∧ 2 ≤ q ∧ q ≤ i+1)
    (ht : ∀ n p, trace n p ≠ 0 → Window 0 n p)
    (j n p : Nat) (nz : layer delta trace j n p ≠ 0) :
    Window j n p := by
  induction j generalizing n p with
  | zero => exact ht n p nz
  | succ j ih =>
    apply Classical.byContradiction
    intro bad
    apply nz
    rw [layer, conv]
    apply sum_zero
    intro i hi
    apply sum_zero
    intro q hq
    by_cases h : delta i q = 0
    · simp [h, Rat.zero_mul]
    by_cases l : layer delta trace j (n-i) (p-q) = 0
    · simp [l, Rat.mul_zero]
    have := hd i q h
    have := ih (n-i) (p-q) l
    unfold Window at *
    omega

theorem beta_index {j n p : Nat} (h : Window j n p) :
    j ≤ p-1-j ∧ p-1-j ≤ n ∧ p = (p-1-j)+1+j ∧
      (p-1-j = 0 → j = 0 ∧ p = 1) := by
  unfold Window at h
  omega

/-- Multiplication by (1-X) and its inverse, on formal coefficients. -/
def difference (a : Nat → Rat) : Nat → Rat
  | 0 => a 0
  | j+1 => a (j+1) - a j

def accumulate (a : Nat → Rat) : Nat → Rat
  | 0 => a 0
  | j+1 => accumulate a j + a (j+1)

theorem cancellation (a : Nat → Rat) : difference (accumulate a) = a := by
  funext j
  cases j <;> simp only [difference, accumulate] <;> grind

def single : Nat → Rat := fun _ => 1
def double (j : Nat) : Rat := j+1
def triple (j : Nat) : Rat := ((j : Rat)+1)*(j+2)/2

theorem photon_weights :
    difference single = (fun j => if j = 0 then 1 else 0) ∧
    accumulate single = double ∧ accumulate double = triple := by
  refine ⟨?_, ?_, ?_⟩ <;> funext j
  · cases j <;> simp [single, difference] <;> grind
  · induction j with
    | zero => simp [accumulate, single, double] <;> grind
    | succ j ih => rw [accumulate, ih]; simp only [double, single, Rat.natCast_add]; grind
  · induction j with
    | zero => simp [accumulate, double, triple] <;> grind
    | succ j ih => rw [accumulate, ih]; simp only [double, triple, Rat.natCast_add]; grind

/-- Rational Taylor prefix, also used in the variable y². -/
structure Jet where
  a : Rat
  b : Rat
  c : Rat
  deriving DecidableEq, Repr

namespace Jet

def embed (x : Rat) : Jet := ⟨x,0,0⟩
def add (x y : Jet) : Jet := ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩
def scale (s : Rat) (x : Jet) : Jet := ⟨s*x.a, s*x.b, s*x.c⟩
def mul (x y : Jet) : Jet := ⟨x.a*y.a, x.a*y.b+x.b*y.a, x.a*y.c+x.b*y.b+x.c*y.a⟩
def prefix3 (f : Nat → Rat) : Jet := ⟨f 0, f 1, f 2⟩
def convolution (f g : Nat → Rat) (n : Nat) :=
  ((List.range (n+1)).map fun i => f i*g (n-i)).sum

theorem through_two (f g : Nat → Rat) :
    prefix3 (convolution f g) = mul (prefix3 f) (prefix3 g) := by
  simp [prefix3, convolution, mul, List.range_succ, Jet.mk.injEq]
  grind

/-- Divide by c+s ε with nonzero constant. -/
def over (x : Jet) (c s : Rat) :=
  let u := x.a/c
  let v := (x.b-s*u)/c
  (⟨u,v,(x.c-s*v)/c⟩ : Jet)

theorem over_iff (x y : Jet) (c s : Rat) (hc : c ≠ 0) :
    over x c s = y ↔ mul y ⟨c,s,0⟩ = x := by
  constructor
  · rintro rfl
    cases x
    simp only [over, mul, Rat.div_mul_cancel hc, Jet.mk.injEq]
    grind
  · intro h
    subst x
    have reduce (p q : Rat) : (q*s + p*c - s*q)/c = p := by
      have : q*s + p*c - s*q = p*c := by grind
      rw [this, Rat.mul_div_cancel hc]
    cases y
    simp only [over, mul, Rat.mul_div_cancel hc, Rat.mul_zero, Rat.zero_add, reduce]

def beta : Nat → Jet
  | 0 => embed 2
  | i+1 => over (mul (beta i) ⟨i,1,0⟩) (4*i+2) 4

theorem regular_rows (i : Nat) : (beta (i+1)).a = 0 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [beta]
    simp only [over, mul, ih]
    grind

def radial (s : Rat) : Nat → Jet
  | 0 => embed 1
  | i+1 => mul ⟨i+1,s,0⟩ (radial s i)

end Jet

open Jet

/-- Monomials in k and w = k/(q+k) after removing the common
k^(ε-1) w^(1-ε). The coefficient is exactly quadratic in ε. -/
structure Term where
  i : Nat
  j : Nat
  coeff : Jet

abbrev Kernel := Rat → Rat → Rat → Rat

def term (x : Term) (k w e : Rat) : Rat :=
  k^x.i * w^x.j * (x.coeff.a + e*x.coeff.b + e^2*x.coeff.c)

def poly : List Term → Kernel
  | [] => fun _ _ _ => 0
  | t :: ts => fun k w e => term t k w e + poly ts k w e

def angular (x : Term) : Jet := over (mul (beta x.i) x.coeff) (x.j+2) (-1)

def sumTerms : List Term → Jet
  | [] => embed 0
  | t :: ts => add (angular t) (sumTerms ts)

/-- The only integral inputs. The map acts on formal polynomial functions,
returning the shifted normalized angular integral through order two. -/
structure Moments where
  integral : Kernel → Jet
  zero : integral (fun _ _ _ => 0) = embed 0
  linear : ∀ f g : Kernel, integral (fun k w e => f k w e + g k w e) =
    add (integral f) (integral g)
  endpointBeta : Nat → Jet
  initial : endpointBeta 0 = embed 2
  step : ∀ i, mul (endpointBeta (i+1)) ⟨4*i+2,4,0⟩ =
    mul (endpointBeta i) ⟨i,1,0⟩
  photon : ∀ x, mul (integral (term x)) ⟨x.j+2,-1,0⟩ =
    mul (endpointBeta x.i) x.coeff

theorem beta_rule (m : Moments) (i : Nat) : m.endpointBeta i = beta i := by
  induction i with
  | zero => exact m.initial
  | succ i ih =>
    have h : 0 ≤ (i : Rat) := Rat.natCast_nonneg
    rw [beta, ← ih]
    exact ((over_iff _ _ _ _ (by grind)).mpr (m.step i)).symm

theorem monomial_rule (m : Moments) (x : Term) : m.integral (term x) = angular x := by
  have h : 0 ≤ (x.j : Rat) := Rat.natCast_nonneg
  rw [angular, ← beta_rule m]
  exact ((over_iff _ _ _ _ (by grind)).mpr (m.photon x)).symm

theorem angular_rule (m : Moments) (ts : List Term) :
    m.integral (poly ts) = sumTerms ts := by
  induction ts with
  | nil => exact m.zero
  | cons t ts ih => rw [poly, m.linear, monomial_rule, ih, sumTerms]

def normalize (n : Nat) (s : Rat) (x : Jet) : Jet :=
  scale (-1/(16*s)) (mul (radial 2 (2*n-3)) x)

theorem bare_rule (m : Moments) (n : Nat) (s : Rat) (f : Kernel) (ts : List Term)
    (eq : ∀ k w e, poly ts k w e = f k w e) :
    normalize n s (m.integral f) = normalize n s (sumTerms ts) := by
  have he : poly ts = f := funext fun k => funext fun w => funext (eq k w)
  rw [← he, angular_rule]

theorem integral_regular (ts : List Term) (pos : ∀ t ∈ ts, 0 < t.i) :
    (sumTerms ts).a = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have rest := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have ht := pos t (List.mem_cons_self ..)
    have bet : (beta t.i).a = 0 := by
      rw [show t.i = (t.i-1)+1 by omega, regular_rows]
    simp only [sumTerms, add, angular, over, mul, bet, rest]
    grind

theorem radial_constant (i : Nat) : (radial 1 i).a = (radial 2 i).a := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [radial, mul, ih]

/-- At every n the unique possible polar row is i=j=0. Supply the
endpoint from the derivative identity and an arbitrary regular remainder. -/
theorem all_orders_pole (m : Moments) (n : Nat) (s P b c : Rat) (ts : List Term)
    (pos : ∀ t ∈ ts, 0 < t.i) :
    let coeff : Jet := ⟨4*(1-4)*(4-4*n)*P,b,c⟩
    let V := normalize n s (m.integral (poly (⟨0,0,coeff⟩ :: ts)))
    let U := scale (P/s) (radial 1 (2*n-3))
    V.a = -3*(n-1)*U.a := by
  simp only [angular_rule, normalize, sumTerms, scale, mul, add, integral_regular ts pos,
    angular, over, beta, embed, radial_constant]
  simp only [Rat.div_def, Rat.inv_mul_rev]
  grind

/-- Dropping only h² when h=-2ε adds 16P ε² at i=j=0. Higher
i give no contribution in the matching window. -/
theorem spectator_regular (i j : Nat) (c : Rat) :
    angular ⟨i+1,j,⟨0,0,c⟩⟩ = embed 0 := by
  simp only [angular, over, mul, regular_rows, embed, Jet.mk.injEq]
  grind

theorem spectator_shift (n : Nat) (s P : Rat) (z : Jet) :
    let U := scale (P/s) (radial 1 (2*n-3))
    normalize n s (add z (angular ⟨0,0,⟨0,0,16*P⟩⟩)) =
      add (normalize n s z) ⟨0,0,-U.a⟩ := by
  simp only [normalize, scale, add, angular, over, mul, beta, embed, radial_constant,
    Jet.mk.injEq, Rat.div_def, Rat.inv_mul_rev]
  grind

/-- Convert the three stripped rows at (i,j) to an epsilon polynomial.
The unreduced weights are a(A+hB)+b(h(B+D)-h²D), h = h0-2ε. -/
def cell (two : Bool) (i j : Nat) (A B D : Rat) : Term :=
  let u := if two then triple j else double j
  let v := if two then double j else single j
  let h : Rat := if two then 0 else 2
  let T := (u+v)*B+v*D
  ⟨i, j, ⟨u*A + h*T - v*h^2*D, -2*T + 4*v*h*D, -4*v*D⟩⟩

theorem cell_weight (two : Bool) (i j : Nat) (A B D k w e : Rat) :
    let u := if two then triple j else double j
    let v := if two then double j else single j
    let h : Rat := (if two then 0 else 2) - 2*e
    term (cell two i j A B D) k w e =
      k^i * w^j * (u*(A+h*B) + v*(h*(B+D)-h^2*D)) := by
  simp only [cell, term]
  grind

/-- Quartic coefficients in k^i w^j, indexed by i first. -/
def quartic (two : Bool) : List Term :=
  if two then
    [cell true 0 0 (48/15) 0 (4/15),
     cell true 1 0 (-176/15) (64/15) 0,
     cell true 2 0 (-352/15) (-32/15) 0,
     cell true 1 1 (16/15) (-64/45) (36/45),
     cell true 2 1 (272/15) (192/45) (-8/45),
     cell true 2 2 (-16/3) (-16/9) (4/9)]
  else
    [cell false 0 0 (-24/45) (-8/45) (-4/45),
     cell false 1 0 (-48/45) (16/45) 0,
     cell false 2 0 (-16/45) (-48/45) 0,
     cell false 1 1 (48/45) (8/45) (16/45),
     cell false 2 1 (56/45) (96/45) (-8/45),
     cell false 2 2 (-8/9) (-8/9) (4/9)]

def h4 : Jet := ⟨1,1/3,-1/45⟩
def c4 (k : Rat) : Jet := ⟨1,-k/3,k*(1+2*k)/45⟩
def r4 (k : Rat) : Jet := ⟨-4,-2*(1-4*k)/3,(1-4*k)*(2+6*k)/45⟩

theorem quartic_seeds (k : Rat) :
    let S : Jet := ⟨1,1/6,1/120⟩
    let t := 1-4*k
    let dc : Jet := ⟨1,-2*k/3,(2*k+6*k^2)/45⟩
    mul S h4 = ⟨1,1/2,1/24⟩ ∧
    mul S (scale k (c4 k)) = ⟨(1-t)/4,(1-t^2)/48,(1-t^3)/1440⟩ ∧
    add (embed 1) (scale k (r4 k)) = scale t dc := by
  simp only [h4, c4, r4, mul, scale, add, embed, Jet.mk.injEq]
  grind

/-- Compute the quartic kernel directly from H, c/k and their derivatives.
Here each Jet is a series through y⁴, and e is epsilon. -/
def quarticKernel (two : Bool) (k w e : Rat) : Rat :=
  let X : Jet := ⟨0,1,0⟩
  let H := h4
  let C := c4 k
  let R := r4 k
  let P := if two then mul H H else H
  let Z := mul (add (mul H H) (scale (-1) X)) C
  let A := if two then scale 16 (mul Z (add (scale (-3) H) (scale (2*k) (mul X C))))
           else scale (-8) Z
  let B := scale (if two then 4 else 2)
    (add (mul P R) (scale 2 (mul X (if two then mul H C else C))))
  let D := scale 4 P
  let h := (if two then 0 else 2) - 2*e
  let U := add A (scale h B)
  let V := add (scale h B) (scale (h*(1-h)) D)
  let delta := scale w (add (embed 1) (scale (-1) C))
  let photon := fun j =>
    add (scale (if two then triple j else double j) U)
        (scale (if two then double j else single j) V)
  (photon 0).c + (mul delta (photon 1)).c + (mul (mul delta delta) (photon 2)).c

theorem quartic_rows (two : Bool) (k w e : Rat) :
    poly (quartic two) k w e = quarticKernel two k w e := by
  cases two <;>
    simp [quartic, poly, cell, term, quarticKernel, h4, c4, r4, double, single, triple,
      embed, scale, add, mul] <;> grind

theorem quartic_bare (m : Moments) :
    normalize 2 1 (m.integral (quarticKernel false)) = ⟨1/15,73/810,323/9720⟩ ∧
    normalize 2 16 (m.integral (quarticKernel true)) = ⟨-1/80,-3/320,671/25920⟩ := by
  rw [bare_rule m 2 1 _ _ (quartic_rows false),
      bare_rule m 2 16 _ _ (quartic_rows true)]
  decide +kernel

def one (two : Bool) : Jet :=
  let H := h4
  let c := if two then (mul H H).c/16 else H.c
  scale c (radial 1 1)

def mix (pure equal : Jet) := add (scale 16 equal) (scale (-2) pure)

theorem quartic_inputs (m : Moments) :
    let pure := normalize 2 1 (m.integral (quarticKernel false))
    let equal := normalize 2 16 (m.integral (quarticKernel true))
    one false = ⟨-1/45,-1/45,0⟩ ∧ mix (one false) (one true) = ⟨1/9,1/9,0⟩ ∧
    pure = ⟨1/15,73/810,323/9720⟩ ∧ mix pure equal = ⟨-1/3,-107/324,169/486⟩ := by
  obtain ⟨p,q⟩ := quartic_bare m
  rw [p, q]
  decide +kernel

/-- ε times the mass-renormalized two-loop coefficient, p = 4-4n. -/
def shell (p : Rat) (u v : Jet) :=
  add v (mul (mul ⟨p,-2,0⟩ ⟨-3/4,-1,-2⟩) u)

theorem shifts (m : Moments) :
    let A := normalize 2 1 (m.integral (quarticKernel false))
    let B := mix A (normalize 2 16 (m.integral (quarticKernel true)))
    let U := one false
    let V := mix U (one true)
    let a := shell (-4) U A
    let b := shell (-4) V B
    a.a = 0 ∧ b.a = 0 ∧ a.b = -8/81 ∧ b.b = 199/324 ∧
    a.b/U.a = 40/9 ∧ (2*a.b-b.b)/(2*U.a-V.a) = 1315/252 := by
  obtain ⟨p,q⟩ := quartic_bare m
  rw [p, q]
  decide +kernel

theorem project (A B x y : Rat) :
    A*(x^2+y^2)+B*x*y = A/4*(2*(x+y))^2 + (2*A-B)/16*(-16*x*y) := by grind

/-- The order ε² in U and ε¹ in V first enter the finite slot of the
three-loop mass correction. v is the shifted second mass coefficient. -/
def correction (p : Rat) (u v U V : Jet) : Jet :=
  let d : Jet := ⟨p,-2,0⟩
  let d2 : Jet := ⟨p,-4,0⟩
  let falling := scale (1/2) (mul d ⟨p-1,-2,0⟩)
  add (mul (mul d2 u) V) (mul (add (mul d v) (mul falling (mul u u))) U)

theorem sensitivity (p du dv u1 u2 v1 v2 : Rat) (U V : Jet) :
    let u : Jet := ⟨-3/4,u1,u2⟩
    let v : Jet := ⟨9/32,v1,v2⟩
    correction p u v (add U ⟨0,0,du⟩) (add V ⟨0,0,dv⟩) =
      add (correction p u v U V) ⟨0,0,9*p^2*du/32-3*p*dv/4⟩ := by
  simp only [correction, add, scale, mul, Jet.mk.injEq]
  grind

end QED.Worldline
