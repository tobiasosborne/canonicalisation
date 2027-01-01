import Std

/-! One AABB pairing. Algebra at the interfaces to the UV expansion,
    heat kernel and regulator. See README.md for the analytic inputs. -/
set_option autoImplicit false
namespace Adjacent

/-- Subtract before taking the four-dimensional limit. The two middle
terms have equal *traces* but need not be equal as operators. -/
theorem subtract {K : Type} [Lean.Grind.Ring K] (r c : K) :
    r*r = (r-c)*(r-c) + (r*c+c*r) - c*c := by grind

/-- The numerators of the mass derivatives are left arbitrary. The
first three equations use equal weights for either differentiated line. -/
theorem lower (p₁ p₂ a b s ss r rs : Rat)
    (one : s = -2*p₁*a)
    (derivOne : -ss = (p₁-1)*s)
    (two : r = -16*b)
    (derivTwo : -(rs+rs) = p₂*r) :
    2*(r+3*rs) - (6*s+9*ss) =
      (48*p₂-32)*b + (30-18*p₁)*p₁*a := by
  subst s r
  grind

/-- Scalar and slash components of a commuting zero-field product.
Here X² = -t. The two leading terms govern the large-t expansion. -/
theorem hard_product (t a v : Rat) :
    (a+t*v) + t*(v-a) = t*(-a+2*v)+a ∧
    (v-a) - (a+t*v) = -t*v+v-2*a := by grind

/-- Angular average after clearing the factor d. f denotes the common
massless bubble times t^(-ε). -/
theorem hard_contraction (d f : Rat) :
    let a := d*f-4
    let v := (d-2)*f/2-1
    d*d*(-a+2*v)-2*(d-2)*v =
      (-2*d*d-(d-2)*(d-2))*f + (2*d*d+2*(d-2)) := by
  dsimp
  grind

/-- Regulator jets at degrees 0,1,2 after poles are cleared. -/
structure Jet where
  a : Rat
  b : Rat
  c : Rat
  deriving DecidableEq, Repr

def plus (x y : Jet) : Jet := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def mul (x y : Jet) : Jet :=
  ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.b*y.b+x.c*y.a⟩

def A : Jet := ⟨-9,11/2,-1/4⟩
def C : Jet := ⟨9,-9/2,-1/4⟩

theorem angular_jets :
    let d := Jet.mk 4 (-2) 0
    let r := Jet.mk 2 (-2) 0
    mul d A = plus (mul ⟨-2,0,0⟩ (mul d d)) (mul ⟨-1,0,0⟩ (mul r r)) ∧
    mul d C = mul ⟨2,0,0⟩ (plus (mul d d) r) := by
  simp only [mul,plus,A,C,Jet.mk.injEq]
  grind

/-- This dry run keeps ζ(2) as an arbitrary number. It cancels between
the hard term and the local pole. -/
theorem tail_jets (z : Rat) :
    let beta := Jet.mk 1 2 (4-z)
    let measure := Jet.mk 1 1 (1-z)
    mul measure (plus (mul ⟨1/2,0,0⟩ (mul A beta)) C) = ⟨9/2,-25/4,-153/8⟩ := by
  simp only [mul,plus,A,C,Jet.mk.injEq]
  grind

theorem tail_limit (z log : Rat) :
    let f := Jet.mk 1 (2-log) z
    let out := plus (mul A f) C
    out.a = 0 ∧ out.b = -17+9*log := by
  simp only [plus,mul,A,C]
  grind

/-- One, two stand for the jets of C₁, ε C₂. -/
def regulator (p : Rat) (one two : Jet) :=
  plus (mul ⟨12-18*p,61,153/2⟩ (mul ⟨p,-2,0⟩ one))
    (mul ⟨48*p-32,-192,0⟩ two)

theorem restore (p : Rat) (one two : Jet) :
    let m := mul ⟨p,-2,0⟩ one
    let ctr := plus (mul ⟨30-18*p,36,0⟩ m) (mul ⟨48*p-32,-192,0⟩ two)
    let tail := mul ⟨9/2,-25/4,-153/8⟩ (mul ⟨-4,0,0⟩ m)
    plus ctr tail = regulator p one two := by
  simp only [regulator,plus,mul,Jet.mk.injEq]
  grind

/-- The two zero-spin states have enough room for both
chiral sectors. Use j+1 as the positive Dirac-level number. -/
theorem level_count (j : Nat) : ((j+1)+1) + j = 2*(j+1) := by omega

/-- Trace of the square in a nonzero Dirac pair, with (1+x)² cleared.
One can use X = [[0,-x],[1,0]], since X² = -x. -/
def num (x a d v : Rat) :=
  (a+d+2*x*v)^2 - 2*(1+x)*(a*d+x*v*v)

theorem paired_trace (x a d v : Rat) :
    (a+x*v)^2 + (d+x*v)^2 - 2*x*(v-a)*(v-d) = num x a d v := by
  unfold num
  grind

/-- Using w=x/(1+x), the trace row can be produced using only products
of Laurent polynomials. -/
theorem compact_trace (x w a d v : Rat) (reparam : w*(1+x) = x) :
    ((1+x)*((1-w)*(a+d)+2*w*v))^2 -
      2*(1+x)*((1+x)*((1-w)*a*d+w*v*v)) = num x a d v := by
  have tr : (1+x)*((1-w)*(a+d)+2*w*v) = a+d+2*x*v := by
    have := congrArg (fun z => z*(a+d-2*v)) reparam
    grind
  have det : (1+x)*((1-w)*a*d+w*v*v) = a*d+x*v*v := by
    have := congrArg (fun z => z*(a*d-v*v)) reparam
    grind
  rw [tr,det]
  rfl

/-- z P'=(2-z)P-2Q follows by differentiating
P=z² E/(E-1)², E=exp z. The equality here clears (E-1)³. -/
theorem heat_derivative (z E : Rat) :
    (2*z*z+z*z*z)*E*(E-1) - 2*z*z*z*E*E =
      (2-z)*z*z*E*(E-1) - 2*z*z*z*E := by grind

/-- Coefficients of P cosh(z) differ from P only in degree two.
Multiply through by 2 E (E-1)². -/
theorem scalar_heat (z E : Rat) :
    z*z*E*(E*E+1) = 2*E*(z*z*E)+z*z*E*(E-1)^2 := by grind

end Adjacent
