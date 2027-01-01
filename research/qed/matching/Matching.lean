import Std

/-! Mass matching after removing one factor of R per loop. The series variable
in Euler is aR. In the rest of the file the series variable is epsilon.
No analytic integrals or identities of transcendental constants are assumed. -/

set_option autoImplicit false
namespace QED.Matching

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

/-- Initial value and first two coefficient equations of
(1+u t+v t²) f' = p (u+2v t) f. -/
structure Euler (u v p : K) (f : Nat → K) : Prop where
  unit : f 0 = 1
  constant : f 1 = p * u * f 0
  linear : 2 * f 2 + u * f 1 = p * (u * f 1 + 2 * v * f 0)

theorem power_coeffs {u v p : K} {f : Nat → K} (h : Euler u v p f) :
    f 1 = p * u ∧ f 2 = p * v + p * (p - 1) * u * u / 2 := by
  obtain ⟨h0,h1,h2⟩ := h
  rw [h0] at h1 h2
  rw [h1] at h2
  constructor <;> grind

/-- At a given field degree the unexpanded mass weights multiply each
bare loop independently. These are the only terms contributing at order t². -/
theorem insertions {u v p q r : K} {f g h : Nat → K}
    (hf : Euler u v p f) (hg : Euler u v q g) (hh : Euler u v r h)
    (one two three : K) :
    one * f 2 + two * g 1 + three * h 0 =
      three + q * u * two + (p * v + p * (p - 1) * u * u / 2) * one := by
  rw [(power_coeffs hf).2, (power_coeffs hg).1, hh.unit]
  grind

/-- A prefix, indexed from zero after the known leading pole is removed. -/
structure Window (α : Type) where
  a : α
  b : α
  c : α
deriving DecidableEq, Repr

namespace Window
def add (x y : Window K) : Window K := ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩
def mul (x y : Window K) : Window K :=
  ⟨x.a*y.a, x.a*y.b + x.b*y.a, x.a*y.c + x.b*y.b + x.c*y.a⟩
def scale (k : K) (x : Window K) : Window K := ⟨k*x.a,k*x.b,k*x.c⟩
def take (f : Nat → K) : Window K := ⟨f 0, f 1, f 2⟩

def sumTo (f : Nat → K) : Nat → K
  | 0 => f 0
  | i + 1 => sumTo f i + f (i+1)

def conv (f g : Nat → K) (n : Nat) : K := sumTo (fun i => f i * g (n-i)) n

omit [Lean.Grind.IsCharP K 0] in
theorem take_mul (f g : Nat → K) : take (conv f g) = (take f).mul (take g) := rfl
omit [Lean.Grind.IsCharP K 0] in
theorem take_add (f g : Nat → K) :
    take (fun i => f i + g i) = (take f).add (take g) := rfl
omit [Lean.Grind.IsCharP K 0] in
theorem take_scale (k : K) (f : Nat → K) :
    take (fun i => k * f i) = (take f).scale k := rfl

/-- The regulator scale can mix poles into the finite slot. Regularity
is invariant under any common normalisation with unit constant term. -/
theorem scale_regular (x : Window K) (a b : K) :
    let y := mul ⟨1,a,b⟩ x
    (y.a = 0 ∧ y.b = 0) ↔ (x.a = 0 ∧ x.b = 0) := by
  simp only [mul]
  grind

omit [Lean.Grind.IsCharP K 0] in
theorem scale_finite (x : Window K) (a b : K) (ha : x.a = 0) (hb : x.b = 0) :
    (mul ⟨1,a,b⟩ x).c = x.c := by
  simp only [mul,ha,hb]
  grind
end Window

open Window

/-- The arguments one, two, u, v are the prefixes of U, εV, εu, ε²v.
p and q are the exponents 4−4n−2ε and 4−4n−4ε. -/
def correction (p q one two u v : Window K) : Window K :=
  let falling := p.mul (p.add ⟨-1,0,0⟩)
  let doubleMass := ((falling.mul u).mul u).scale (1/2)
  ((q.mul u).mul two).add (((p.mul v).add doubleMass).mul one)

omit [Lean.Grind.IsCharP K 0] in
/-- The finite-slot rule is exact for arbitrary higher coefficients. -/
theorem truncation (p q one two u v : Nat → K) :
    let first := conv (conv q u) two
    let falling := conv p (fun i => p i + (if i = 0 then -1 else 0))
    let doubleMass := conv (conv falling u) u
    let second := conv (fun i => conv p v i + 1/2 * doubleMass i) one
    take (fun i => first i + second i) =
      correction (take p) (take q) (take one) (take two) (take u) (take v) := by
  rfl

def m1 : Window K := ⟨-3/4,-1,-2⟩

def m2 (P Z H : K) : Window K :=
  ⟨9/32,45/64,199/128 - 3*Z/4 - 5*P/16 + H/2⟩

def counterterm (n P Z H : K) (one two : Window K) : Window K :=
  correction ⟨4-4*n,-2,0⟩ ⟨4-4*n,-4,0⟩ one two m1 (m2 P Z H)

/-- Predict both bare poles from the one-loop prefix and the finite
two-loop result. No two-loop evanescent coefficient is needed here. -/
theorem pole_prediction (p P Z H : K) (one two : Window K) (finite : K)
    (pole : two.a = 3*p*one.a/4)
    (match2 : two.b = finite + (p-3/2)*one.a + 3*p*one.b/4) :
    let c := correction ⟨p,-2,0⟩ ⟨p,-4,0⟩ one two m1 (m2 P Z H);
    -c.a = 9*p*p*one.a/32 ∧
    -c.b = 3*p*finite/4 + p*(3*p/4-141/64)*one.a + 9*p*p*one.b/32 := by
  simp only [correction,add,mul,scale,m1,m2,pole,match2]
  constructor <;> grind

/-- P=π², Z=ζ(3), H=π² log(2) remain indeterminates. -/
theorem four_ct (P Z H : K) :
    counterterm 2 P Z H ⟨1/240,1/240,0⟩ ⟨-1/80,-3/320,671/25920⟩ =
      ⟨-3/160,-7/256,4403/34560+P/192+Z/80-H/120⟩ := by
  simp only [counterterm,correction,add,mul,scale,m1,m2,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem six_ct (P Z H : K) :
    counterterm 3 P Z H ⟨-1/1008,-11/6048,-1/1008⟩ ⟨1/168,263/20160,827/115200⟩ =
      ⟨1/56,727/13440,7493/268800-5*P/2016-Z/168+H/252⟩ := by
  simp only [counterterm,correction,add,mul,scale,m1,m2,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

/-- The weights include both cyclically related adjacent Wick pairings,
the log determinant, three Fourier measures and b^(2n) = z^n / 4^n. -/
def combine (n : Nat) (adjacent crossed : Window K) : Window K :=
  ((adjacent.scale 2).add crossed).scale (1 / (128 * 4^n))

theorem four_bare (Z : K) :
    combine 2 ⟨112/5,332/15,-281026/405 + 512*Z⟩
      ⟨-32/5,176/15,1885163/1620 - 38257*Z/40⟩ =
    ⟨3/160,7/256,-24203/221184 + 2703*Z/81920⟩ := by
  simp only [combine,scale,add,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

/-- Conditional algebra, with the two stripped Laurent triples as inputs.
No equality of Feynman integrals is asserted by this theorem. -/
theorem four_matching (P Z H : K) :
    add (combine 2 ⟨112/5,332/15,-281026/405 + 512*Z⟩
      ⟨-32/5,176/15,1885163/1620 - 38257*Z/40⟩)
      (counterterm 2 P Z H ⟨1/240,1/240,0⟩ ⟨-1/80,-3/320,671/25920⟩) =
      ⟨0,0,2209/122880 + P/192 + 3727*Z/81920 - H/120⟩ := by
  rw [four_bare, four_ct]
  simp only [add,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem six_bare (Z : K) :
    combine 3 ⟨-1664/21,-70688/315,-4169804/1575 + 2048*Z⟩
      ⟨256/21,256/45,65203087/12600 - 1451399*Z/336⟩ =
    ⟨-1/56,-727/13440,-1513777/103219200 - 75143*Z/2752512⟩ := by
  simp only [combine,scale,add,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem six_matching (P Z H : K) :
    add (combine 3 ⟨-1664/21,-70688/315,-4169804/1575 + 2048*Z⟩
      ⟨256/21,256/45,65203087/12600 - 1451399*Z/336⟩)
      (counterterm 3 P Z H ⟨-1/1008,-11/6048,-1/1008⟩ ⟨1/168,263/20160,827/115200⟩) =
      ⟨0,0,272707/20643840 - 5*P/2016 - 30509*Z/917504 + H/252⟩ := by
  rw [six_bare, six_ct]
  simp only [add,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem eight_matching (P Z H : K) :
    add (combine 4 ⟨2432/5,2848288/1575,-77279984/11025 + 8192*Z⟩
      ⟨-256/5,-122624/1575,1225060117961/67737600 - 61651673*Z/4096⟩)
      (counterterm 4 P Z H ⟨1/1440,137/86400,1/768⟩ ⟨-1/160,-7313/403200,-149/7200⟩) =
      ⟨0,0,-10583339089/317089382400 + P/384 + 31480259*Z/671088640 - H/240⟩ := by
  simp only [combine,counterterm,correction,add,mul,scale,m1,m2,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

omit [Lean.Grind.IsCharP K 0] in
/-- Even a perfect pole test cannot detect a change of finite mass scheme. -/
theorem mass_mutation (p q one two u v : Window K) (delta : K) :
    correction p q one two u (v.add ⟨0,0,delta⟩) =
      (correction p q one two u v).add ⟨0,0,p.a*delta*one.a⟩ := by
  simp only [correction,add,mul,scale,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

end QED.Matching
