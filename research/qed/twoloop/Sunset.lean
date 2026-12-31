import Init

/-! Exact spinor sunset arithmetic. See README for the analytic inputs. -/
set_option autoImplicit false
namespace TwoLoop

/-- Shifted convolution at coefficient n: index zero of d stores d₁. -/
def tail (d q : Nat → Rat) (n : Nat) : Rat :=
  ((List.range n).map fun i => d (n-1-i) * q i).sum

/-- Solve D Q = A one coefficient at a time for D₀ = 1. -/
def quotient (a d : Nat → Rat) (n : Nat) : Rat :=
  a n - ((List.range n).attach.map fun i =>
    d (n-1-i.val) * quotient a d i.val).sum
termination_by n
decreasing_by exact List.mem_range.mp i.property

theorem quotient_solves (a d : Nat → Rat) (n : Nat) :
    quotient a d n + tail d (quotient a d) n = a n := by
  rw [quotient]
  simp [tail, Rat.sub_add_cancel]

theorem quotient_unique (a d q : Nat → Rat)
    (h : ∀ n, q n + tail d q n = a n) : q = quotient a d := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply Rat.add_right_cancel (tail d q n)
    rw [h n, ← quotient_solves a d n]
    congr 1
    unfold tail
    congr 1
    exact List.map_congr_left (fun i hi => by rw [ih i (List.mem_range.mp hi)])

/-- Symmetry reduction for two proper times, including the coincident root. -/
def powerSum (k : Rat) : Nat → Rat
  | 0 => 2
  | 1 => 1
  | n+2 => powerSum k (n+1) - k * powerSum k n

theorem powerSum_spec (u v : Rat) (hu : u+v=1) (n : Nat) :
    powerSum (u*v) n = u^n+v^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [powerSum]; decide +kernel
    | 1 => simp [powerSum, hu]
    | n+2 =>
      rw [powerSum, ih (n+1) (by omega), ih n (by omega)]
      simp only [Rat.pow_succ]
      have hp : (u^n*u + v^n*v) * (u+v) = u^n*u + v^n*v := by rw [hu, Rat.mul_one]
      grind

/-- One plane after the Gaussian integral, at a fixed field order. -/
structure Plane where
  p : Rat
  q : Rat
  r : Rat

def unit : Plane := ⟨1, 0, 1⟩

def j1 (k w : Rat) := w*k/3
def j2 (k w : Rat) := -w*k*(1-3*k)/45
def j3 (k w : Rat) := 2*w*k*(1-5*k+5*k^2)/945

def first (k w : Rat) : Plane :=
  ⟨(1-2*k)/3 - j1 k w, k, -(1-2*k)/3 - 2*j1 k w⟩

def second (k w : Rat) : Plane :=
  let a := first k w
  let s := 1-4*k+2*k^2
  let b := j1 k w
  let c := j2 k w
  ⟨-s/45 + k^2/9 - c - b*a.p, -b*a.q,
   s/15 + k^2/9 - 2*b*a.r - (2*c+b^2)⟩

def third (k w : Rat) : Plane :=
  let a := first k w
  let b := second k w
  let s := 1-6*k+9*k^2-2*k^3
  let t := k^2*(1-2*k)
  let f := j1 k w
  let g := j2 k w
  let l := j3 k w
  ⟨2*s/945 - t/135 - l - g*a.p - f*b.p, -g*a.q - f*b.q,
   -10*s/945 - t/45 - 2*f*b.r - (2*g+f^2)*a.r - (2*l+2*f*g)⟩

/-- (p+2ε) M + w V, with the full spectator contribution. -/
def kernel (p w e : Rat) (a b : Plane) : Rat :=
  let d := 4-2*e
  let pp := a.p*b.p
  let pq := a.p*b.q + a.q*b.p
  let qq := a.q*b.q
  (p+2*e)*(d*pp+(d-4)*pq+(d-8)*qq) +
    w*((d-4)/2*((d-2)*pp+(d-6)*pq+(d-10)*qq) +
       (d-2)*(a.r*b.p+b.r*a.p)+(d-6)*(a.r*b.q+b.r*a.q))

theorem exchange (p w e : Rat) (a b : Plane) :
    kernel p w e a b = kernel p w e b a := by
  unfold kernel
  grind

/-- Exact polynomials in epsilon up to degree two, also used as Taylor jets. -/
structure Jet where
  a : Rat
  b : Rat
  c : Rat
  deriving DecidableEq, Repr

def Jet.eval (q : Jet) (e : Rat) := q.a + e*(q.b + e*q.c)

abbrev Table := List (List Jet)
def horner {α : Type} (f : α → Rat) (x : Rat) : List α → Rat
  | [] => 0
  | y :: ys => f y + x * horner f x ys

def value (t : Table) (k w e : Rat) :=
  horner (horner (fun q => Jet.eval q e) w) k t

def pure4 : Table :=
  [[⟨-8,-4,4⟩, ⟨4,-2,-2⟩],
   [⟨32,16,-16⟩, ⟨-48,-8,24⟩, ⟨16,-8,-8⟩],
   [⟨24,12,-12⟩, ⟨84,54,38⟩, ⟨32,44,-36⟩, ⟨40,-50,10⟩]]

def mixed4 : Table :=
  [[⟨8,4,-4⟩, ⟨-4,2,2⟩],
   [⟨-32,-40,-8⟩, ⟨12,8,12⟩, ⟨-4,8,-4⟩],
   [⟨-40,-44,-4⟩, ⟨-8,54,10⟩, ⟨40,0,-8⟩, ⟨8,-10,2⟩]]

def equal6 : Table :=
  [[⟨-160,0,40⟩, ⟨80,-60,-20⟩],
   [⟨960,336,-72⟩, ⟨-1020,24,108⟩, ⟨228,-192,-36⟩],
   [⟨-768,-1344,-480⟩, ⟨2496,3408,1392⟩, ⟨288,-1392,-1248⟩, ⟨-336,0,336⟩],
   [⟨-1024,-1008,-248⟩, ⟨5540,4992,1156⟩, ⟨-1044,-4320,-1860⟩,
    ⟨-3752,-1680,1232⟩, ⟨-1400,1680,-280⟩]]

theorem pure4_kernel (k w e : Rat) :
    value pure4 k w e = 45 * kernel 2 w e (second k w) unit := by
  simp only [pure4, value, horner, Jet.eval, kernel, second, first, unit, j1, j2]
  grind

theorem mixed4_kernel (k w e : Rat) :
    value mixed4 k w e = 9 * kernel 2 w e (first k w) (first k w) := by
  simp only [mixed4, value, horner, Jet.eval, kernel, first, j1]
  grind

theorem equal6_kernel (k w e : Rat) :
    value equal6 k w e = 945 * 2 * (kernel 4 w e (third k w) unit +
        kernel 4 w e (second k w) (first k w)) := by
  simp only [equal6, value, horner, Jet.eval, kernel, third, second, first, unit, j1, j2, j3]
  grind


namespace Jet

def const (a : Rat) : Jet := ⟨a,0,0⟩
def eps : Jet := ⟨0,1,0⟩
def add (x y : Jet) : Jet := ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩
def mul (x y : Jet) : Jet :=
  ⟨x.a*y.a, x.a*y.b + x.b*y.a, x.a*y.c + x.b*y.b + x.c*y.a⟩
def scale (a : Rat) (x : Jet) : Jet := ⟨a*x.a, a*x.b, a*x.c⟩

def ratio (x y : Jet) : Jet :=
  let u := x.a / y.a
  let v := (x.b-u*y.b) / y.a
  ⟨u,v,(x.c-u*y.c-v*y.b) / y.a⟩

theorem ratio_correct (x y : Jet) (h : y.a ≠ 0) : mul (ratio x y) y = x := by
  cases x
  simp only [mul, ratio, Rat.div_mul_cancel h]
  congr 1 <;> grind

theorem ratio_unique (x y q : Jet) (h : y.a ≠ 0) (eq : mul q y = x) :
    ratio x y = q := by
  subst x
  cases q
  have el (a b : Rat) : a+b-a=b := by grind
  have el3 (a b c : Rat) : a+b+c-a-b=c := by grind
  simp only [ratio, mul, Rat.mul_div_cancel h, el, el3]

/-- (1 + slope * ε)_n through ε². -/
def rise (slope : Rat) : Nat → Jet
  | 0 => const 1
  | n+1 => mul ⟨n+1,slope,0⟩ (rise slope n)

def moment (p r j : Nat) : Jet :=
  let u := if r = 0 then const 2 else
    let x := rise 1 (r-1)
    ratio (mul eps (mul x x)) (rise 2 (2*r-1))
  let w := ratio (rise 0 j) (rise (-1) (j+1))
  mul (rise 2 (p-1)) (mul u w)

def row (p r j : Nat) : List Jet → Jet
  | [] => const 0
  | h :: t => add (mul (moment p r j) h) (row p r (j+1) t)

def integrate (p r : Nat) : Table → Jet
  | [] => const 0
  | h :: t => add (row p r 0 h) (integrate p (r+1) t)

def bare (p : Nat) (den : Rat) (table : Table) :=
  scale (-1/(4*den)) (integrate p 0 table)

def mass (p : Nat) (h : Rat) :=
  scale h (ratio (mul (rise 1 p) ⟨3,-2,0⟩) ⟨2,-4,0⟩)

end Jet

open Jet

theorem pure4_bare :
    bare 2 45 pure4 = ⟨1/15,73/810,323/9720⟩ := by decide +kernel

theorem mixed4_bare :
    bare 2 9 mixed4 = ⟨-1/3,-107/324,169/486⟩ := by decide +kernel

theorem equal6_bare :
    bare 4 (945*64) equal6 = ⟨1/168,263/20160,827/115200⟩ := by decide +kernel

/-- Analytic input on polynomial kernels: linearity and the beta-gamma integral
    on a monomial. The value is shifted by one power of ε to remove the pole. -/
abbrev Integrand := Rat → Rat → Rat → Rat

structure Moments (p : Nat) where
  I : Integrand → Jet
  zero : I (fun _ _ _ => 0) = const 0
  linear : ∀ f g : Integrand, I (fun k w e => f k w e + g k w e) = add (I f) (I g)
  scalar : ∀ (c : Rat) (f : Integrand),
    I (fun k w e => c * f k w e) = scale c (I f)
  beta : ∀ (r j : Nat) (q : Jet),
    I (fun k w e => k^r * w^j * q.eval e) = mul (moment p r j) q

variable {p : Nat}

theorem row_correct (m : Moments p) (r j : Nat) (xs : List Jet) :
    m.I (fun k w e => k^r * w^j * horner (fun q => Jet.eval q e) w xs) =
      row p r j xs := by
  induction xs generalizing j with
  | nil => simp [horner, row, m.zero]
  | cons x xs ih =>
    rw [row, ← m.beta, ← ih (j+1), ← m.linear]
    congr 1
    funext k w e
    simp only [horner, Rat.pow_succ]
    grind

theorem integrate_correct (m : Moments p) (r : Nat) (t : Table) :
    m.I (fun k w e => k^r * value t k w e) = integrate p r t := by
  induction t generalizing r with
  | nil => simp [value, horner, integrate, m.zero]
  | cons x xs ih =>
    rw [integrate, ← row_correct m, ← ih (r+1), ← m.linear]
    congr 1
    funext k w e
    simp only [value, horner, Rat.pow_succ, Rat.pow_zero, Rat.mul_one]
    grind

theorem bare_correct (m : Moments p) (t : Table) (s : Rat) (hs : s ≠ 0)
    (f : Integrand) (h : ∀ k w e, value t k w e = s * f k w e) :
    scale (-1/4) (m.I f) = bare p s t := by
  have he : value t = fun k w e => s * f k w e := funext fun k =>
    funext fun w => funext (h k w)
  rw [bare, ← integrate_correct m]
  simp only [Rat.pow_zero, Rat.one_mul, he, m.scalar, scale]
  have hw : -1/(4*s) * s = -1/4 := by
    rw [Rat.div_def, Rat.inv_mul_rev, Rat.div_def]
    have := Rat.inv_mul_cancel s hs
    grind
  congr 1 <;> rw [← Rat.mul_assoc, hw]

def pureSunset : Integrand := fun k w e => kernel 2 w e (second k w) unit
def mixedSunset : Integrand := fun k w e => kernel 2 w e (first k w) (first k w)
def sd6Sunset : Integrand := fun k w e =>
  2 * (kernel 4 w e (third k w) unit + kernel 4 w e (second k w) (first k w)) / 64

theorem four_photon_sunset (m : Moments 2) :
    scale (-1/4) (m.I pureSunset) = ⟨1/15,73/810,323/9720⟩ ∧
    scale (-1/4) (m.I mixedSunset) = ⟨-1/3,-107/324,169/486⟩ :=
  ⟨(bare_correct m pure4 45 (by decide +kernel) pureSunset pure4_kernel).trans pure4_bare,
   (bare_correct m mixed4 9 (by decide +kernel) mixedSunset mixed4_kernel).trans mixed4_bare⟩

theorem self_dual_six_sunset (m : Moments 4) :
    scale (-1/4) (m.I sd6Sunset) = ⟨1/168,263/20160,827/115200⟩ := by
  rw [← equal6_bare]
  apply bare_correct m equal6 (945*64) (by decide +kernel)
  intro k w e
  rw [equal6_kernel, sd6Sunset]
  grind


/-- The on-shell projection integrates to 2/(1−2ε) + (d−2)/(2−2ε).
    The result here has already been multiplied by −1/4 and stripped of R/ε. -/
theorem self_energy (e : Rat) (h : 1-2*e ≠ 0) (h' : 2-2*e ≠ 0) :
    -(2/(1-2*e)+(2-2*e)/(2-2*e))/4 = -(3-2*e)/(4*(1-2*e)) := by
  have a : (2-2*e)/(2-2*e) = 1 := Rat.mul_inv_cancel _ h'
  rw [a, Rat.div_def (-(3-2*e)), Rat.inv_mul_rev]
  rw [Rat.div_def (2 : Rat)]
  have := Rat.mul_inv_cancel _ h
  grind

/-- ε z₁ / R. -/
def z1 := ratio ⟨-3,2,0⟩ ⟨4,-8,0⟩

theorem z1_series : z1 = ⟨-3/4,-1,-2⟩ := by decide +kernel

/-- n≥2 has p=2n−2. Here the parameter p is shifted down by one. -/
theorem mass_derivative (p : Nat) (h : Rat) :
    mass (p+1) h =
    mul z1 (mul ⟨-2*((p:Rat)+1),-2,0⟩ (scale h (rise 1 p))) := by
  rw [z1_series, mass, rise]
  simp only [scale, mul, ratio]
  congr 1 <;> grind

def massEnd (p h : Rat) : Jet := scale h ⟨4*p,8-2*p,-4⟩
def vecEnd (p h : Rat) : Jet := scale h ⟨-2*p,2*p-2,2⟩

theorem endpoint_kernel (i j w e x y : Rat) :
    let p := 2*(i+j)-2
    kernel p w e ⟨x,0,(1-2*i)*x⟩ ⟨y,0,(1-2*j)*y⟩ =
    (massEnd p (x*y)).eval e + w * (vecEnd p (x*y)).eval e := by
  simp only [kernel, massEnd, vecEnd, scale, Jet.eval]
  grind

theorem positive_row (p r j : Nat) (xs : List Jet) :
    (row p (r+1) j xs).a = 0 := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp [row, add, mul, moment, eps, ratio, ih, Rat.div_def, Rat.add_zero]

theorem positive_integral (p r : Nat) (xs : Table) :
    (integrate p (r+1) xs).a = 0 := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    simp only [integrate, add, positive_row, ih, Rat.zero_add]

def splitKernel (p h : Rat) (t : Table) : Integrand :=
  fun k w e => ((massEnd p h).eval e + w * (vecEnd p h).eval e) + k*value t k w e

theorem rise_constant (s : Rat) (n : Nat) : (rise s n).a = (rise 0 n).a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rise, mul, ih]

/-- Applies to every finite polynomial remainder after removing the endpoint. -/
theorem all_orders_pole (p : Nat) (m : Moments (p+1)) (h : Rat) (t : Table) :
    (scale (-1/4) (m.I (splitKernel (p+1) h t))).a + (mass (p+1) h).a = 0 := by
  have h0 := m.beta 0 0 (massEnd (p+1) h)
  have h1 := m.beta 0 1 (vecEnd (p+1) h)
  have hr := integrate_correct m 1 t
  simp only [Rat.pow_zero, Rat.pow_one, Rat.mul_one, Rat.one_mul] at h0 h1 hr
  unfold splitKernel
  rw [m.linear, m.linear, h0, h1, hr]
  simp only [add, scale, positive_integral, mass, massEnd, vecEnd, moment, ratio, mul,
    rise, const, Nat.add_sub_cancel, ↓reduceIte, rise_constant 1, rise_constant 2]
  grind


/-- H(z) sinh(z)/z = cosh(z) through degree six, h₀=1. -/
theorem coth_coefficients (a b c : Rat)
    (h1 : a+1/6=1/2) (h2 : b+a/6+1/120=1/24)
    (h3 : c+b/6+a/120+1/5040=1/720) :
    a = 1/3 ∧ b = -1/45 ∧ c = 2/945 := by grind

def one (p : Nat) (h : Rat) := scale h (rise 1 (p-1))

theorem lower_self_dual :
    one 2 ((2*(-1/45)+(1/3)^2)/16) = ⟨1/240,1/240,0⟩ ∧
    one 4 ((2*(2/945)+2*(1/3)*(-1/45))/64) = ⟨-1/1008,-11/6048,-1/1008⟩ := by
  decide +kernel

theorem self_dual_four_sunset (m : Moments 2) :
    scale (1/16) (add (scale 2 (scale (-1/4) (m.I pureSunset)))
                        (scale (-1/4) (m.I mixedSunset))) = ⟨-1/80,-3/320,671/25920⟩ := by
  rw [(four_photon_sunset m).1, (four_photon_sunset m).2]
  decide +kernel

def renPure (m : Moments 2) :=
  add (scale (-1/4) (m.I pureSunset)) (mass 2 (-1/45))
def renMixed (m : Moments 2) :=
  add (scale (-1/4) (m.I mixedSunset)) (mass 2 ((1/3)^2))

theorem four_photon_renormalized (m : Moments 2) :
    renPure m = ⟨0,-8/81,-605/1944⟩ ∧ renMixed m = ⟨0,199/324,503/243⟩ := by
  rw [renPure, renMixed, (four_photon_sunset m).1, (four_photon_sunset m).2]
  decide +kernel

theorem project (a b x y : Rat) :
    a*(x^2+y^2)+b*x*y = a/4*(2*(x+y))^2 + (2*a-b)/16*(-16*x*y) := by grind

def shiftA (m : Moments 2) := (renPure m).b / (one 2 (-1/45)).a
def shiftB (m : Moments 2) :=
  (2*(renPure m).b-(renMixed m).b)/(2*(one 2 (-1/45)).a-(one 2 ((1/3)^2)).a)

theorem wilson_shifts (m : Moments 2) :
    shiftA m = 40/9 ∧ shiftB m = 1315/252 ∧
    shiftB m - shiftA m = 65/84 ∧ (7*shiftB m-4*shiftA m)/3 = 25/4 := by
  unfold shiftA shiftB
  rw [(four_photon_renormalized m).1, (four_photon_renormalized m).2]
  decide +kernel

theorem finite_mass_ambiguity (m : Moments 2) (δ : Rat) :
    let a := (renPure m).b - 4*δ*(-1/45)
    let b := (renMixed m).b - 4*δ/9
    a / (-1/45) = 40/9-4*δ ∧ (2*a-b)/(2*(-1/45)-1/9) = 1315/252-4*δ := by
  rw [(four_photon_renormalized m).1, (four_photon_renormalized m).2]
  grind

/-- The trace difference after expanding S [K,χ] S V. Inverse identities
    are assumed inside a cyclic regularized trace. -/
theorem internal_ward {A : Type} [Mul A] [One A] (tr : A → Rat) (s k χ v : A)
    (assoc : ∀ a b c : A, (a*b)*c=a*(b*c)) (left : ∀ a : A, 1*a=a)
    (right : ∀ a : A, a*1=a) (cyclic : ∀ a b : A, tr (a*b)=tr (b*a))
    (sk : s*k=1) (ks : k*s=1) (locality : v*χ=χ*v) :
    tr ((((s*k)*χ)*s)*v) - tr ((((s*χ)*k)*s)*v) = 0 := by
  rw [sk, left, assoc (s*χ) k s, ks, right, assoc χ, cyclic χ, assoc s v, locality,
    assoc s χ, Rat.sub_self]

abbrev Vec := Fin 4 → Rat
abbrev Form := Fin 4 → Fin 4 → Rat
def zeroForm : Form := fun _ _ => 0
def field (k u : Vec) : Form := fun i j => k i * u j - k j * u i

theorem field_longitudinal (k : Vec) : field k k = zeroForm := by
  funext i j
  change k i*k j-k j*k i=0
  grind

/-- Each symmetric bilinear invariant contributes the three pair partitions. -/
def channel (b : Form → Form → Rat) (a c d f : Form) :=
  8*(b a c * b d f + b a d * b c f + b a f * b c d)

theorem external_ward (b : Form → Form → Rat)
    (left : ∀ a, b zeroForm a = 0) (right : ∀ a, b a zeroForm = 0)
    (k : Vec) (a c d f : Form)
    (longitudinal : a = field k k ∨ c = field k k ∨ d = field k k ∨ f = field k k) :
    channel b a c d f = 0 := by
  rw [field_longitudinal] at longitudinal
  rcases longitudinal with h | h | h | h <;>
    simp [channel, h, left, right, Rat.add_zero]


/-! Equal-plane specialization. H = q coth q, D = H²−q², s = v H_u + u H_v,
    t = uv q², l = log(s)/(s−1), g = (s*l−1)/(s−1). -/

/-- Algebra behind the addition formula, including both vector factors. -/
theorem coth_addition (a b u v q : Rat) (hu : u+v=1) (hab : a+b ≠ 0) :
    let s := v*(u*q*a) + u*(v*q*b)
    let h := q*((a*b+1)/(a+b))
    let d := h^2-q^2
    (u*q*a)*(v*q*b)+u*v*q^2 = h*s ∧
    ((u*q*a)^2-(u*q)^2)*((v*q*b)^2-(v*q)^2) = d*s^2 ∧
    u*q+v*q = q := by
  have inv := Rat.inv_mul_cancel _ hab
  simp only [Rat.div_def]
  grind

/-- At equal fields, group both spin factors before integrating w.
    j denotes 1/J, so no nonzero hypothesis is needed here. -/
theorem diagonal_kernel (p w e h d s t j : Rat) :
    let a : Plane := ⟨(h*s-t)*j,t*j,d*s^2*j^2⟩
    let dim := 4-2*e
    kernel p w e a a =
      (p+2*e)*(dim*h^2*s-8*h*t)*(s*j^2)
      - e*((dim-2)*h^2*s-8*h*t)*(s*w*j^2)
      + d*((dim-2)*h*s-4*t)*(2*s^2*w*j^3) := by
  simp only [kernel]
  grind

/-- Regular w moments through order ε, represented by their first two
    coefficients. The third entry of each input is arbitrary. -/
def diagonalJet (p h d s t l g a b c x : Rat) : Jet :=
  let dim : Jet := ⟨4,-2,0⟩
  let dim2 : Jet := ⟨2,-2,0⟩
  let pair := fun m => add (scale (h^2*s) m) (const (-8*h*t))
  add (mul (mul ⟨p,2,0⟩ (pair dim)) ⟨1,l,a⟩)
    (add (mul (mul ⟨0,-1,0⟩ (pair dim2)) ⟨g,b,c⟩)
      (mul (scale d (add (scale (h*s) dim2) (const (-4*t)))) ⟨1,l+g,x⟩))

theorem diagonal_first_order (p h d s t l g a b c x : Rat) :
    let res := diagonalJet p h d s t l g a b c x
    let f := (4*p*h^2+2*d*h)*s - (8*p*h+4*d)*t
    res.a = f ∧ res.b = ((8-2*p)*h^2-2*d*h)*s - 16*h*t + f*l +
      ((2*d*h-2*h^2)*s+(8*h-4*d)*t)*g := by
  simp only [diagonalJet, mul, add, scale, const]
  grind

theorem diagonal_averages (s l g logS : Rat)
    (hl : (s-1)*l = logS) (hg : (s-1)*g = s*l-1) :
    s*l = l+logS ∧ s*g = g+s*l-1 ∧ s*g = g+l+logS-1 := by grind

/-- Endpoint w integral before multiplying by 2h/ε, through ε². -/
theorem integrated_endpoint (p : Rat) :
    add (ratio (massEnd p 1) ⟨1,-1,0⟩) (ratio (vecEnd p 1) ⟨2,-3,1⟩) =
    ⟨3*p,7+3*p/2,7/2+7*p/4⟩ := by
  simp only [massEnd, vecEnd, add, scale, ratio]
  congr 1 <;> grind


/-- Coefficients in X = -w (σ−1). Multiplication by J = 1-X is the
    first difference, proving the inverse powers used in the second check. -/
def timesJ (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | n+1 => f (n+1) - f n

def geometric2 (n : Nat) : Rat := (n : Rat)+1
def geometric3 (n : Nat) : Rat := ((n : Rat)+1)*((n : Rat)+2)/2

theorem geometric_powers :
    timesJ geometric3 = geometric2 ∧ timesJ geometric2 = (fun _ => 1) ∧
    timesJ (fun _ => 1) = (fun n => if n = 0 then 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext n <;> cases n <;>
    simp [timesJ, geometric3, geometric2, Rat.natCast_add] <;> grind

end TwoLoop
