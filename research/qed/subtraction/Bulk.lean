import Std

/-! Four-dimensional crossing integral in one positive-displacement wedge.
    The improper integrals and Laurent constants are analytic inputs, see
    bulk.md. All period symbols in the algebra are free variables. -/
set_option autoImplicit false
namespace Bulk

theorem wedge (x y s : Rat) :
    let b := x*y+x*(1-y)*s
    let a := x-b
    let c := y-b
    let t := 1-x-y+b
    a+b+c+t=1 ∧ a+b=x ∧ b+c=y ∧ a*c-b*t=x*y-b ∧
    a*b*c+a*b*t+a*c*t+b*c*t = x*(1-x)*y*(1-y)-(x*y-b)^2 := by
  dsimp
  grind

/-- Multiply all times by (1+R Y)(1+Y). The four numerators below
are also the inputs of the staged binomial transform. -/
theorem numerators (R Y s : Rat) :
    let a := R*Y*(1-s)
    let b := R*Y*(Y+s)
    let c := Y*(1-R*s)
    let t := 1+R*Y*s
    a+b = R*Y*(1+Y) ∧ c+b = Y*(1+R*Y) ∧
    a+b+c+t=(1+R*Y)*(1+Y) ∧
    b*(1+R*Y)*(1+Y)-(a+b)*(c+b) = R*Y*(1+R*Y)*(1+Y)*s := by
  dsimp
  grind

theorem stages (a b c t U V i j k l : Int) :
    let w := a+b+c+t+1
    w+U+V+j+l-t = a+b+c+1+U+V+j+l ∧
    w+U+(k-c)+l-t = a+b+1+U+k+l ∧
    (i+b-j)+k+l = i+(b-j)+k+l := by
  dsimp
  omega

/-- Every residual r=0 or d=0 mode has at most one edge to remove. -/
theorem bounds (r d A B h g l : Int)
    (r₀ : 0 ≤ r) (d₀ : 0 ≤ d) (sum : 0 < r+d)

    (ht : h=A+d-r) (gt : g=B+r-d) (nonneg : 0 ≤ l) :
    0 ≤ r+l ∧ 0 ≤ d+l ∧
    (r+l=0 → l=0 ∧ 0<d ∧ h=A+d) ∧
    (d+l=0 → l=0 ∧ 0<r ∧ g=B+r) := by omega

theorem reflect (r A a b : Int) :
    (r+b-A)+a-(a+b-A) = r := by omega

/-- Clearing one beta recursion. At B=0 the inverse of the finite
product with linear coefficients 2/i has quadratic coefficient 2 S. -/
theorem edgeJet (H H₂ x : Rat) :
    let Q := H^2+H₂
    (H+x)^2+(H₂+x*x) = Q+2*x*(H+x) ∧
    (-2*(H+x)+2*x = -2*H) ∧
    2*(Q+2*x*(H+x))-4*x*(H+x)=2*Q := by dsimp; grind

/-- Laurent constant from the Y endpoints. c at 0 and d at infinity
multiply R^rho and R^(-rho), respectively. -/
theorem endpoints (c d t r : Rat) :
    c*(1+r*t)+d*(1-r*t) = c+d+2*r*((c-d)*t/2) := by grind

/-- The nonconstant primitives of (1+x)^(-j) differ by one
ordinary harmonic summand. -/
theorem arcShift (c t H j x : Rat) (unit : j*x=1) :
    j*((-c*(H+x+t))-(-c*(H+t))) = -c := by
  have := congrArg (fun z => z*c) unit
  grind

/-- Synthetic division, low degree first. The list stores the
coefficients of the as-yet undivided polynomial. -/
def poly (x : Rat) : List Rat → Rat
  | [] => 0
  | a::xs => a+x*poly x xs

def divide (p : Rat) : List Rat → Rat × List Rat
  | [] => (0,[])
  | [a] => (a,[])
  | a::b::xs =>
    let (r,q) := divide p (b::xs)
    (a-p*r,r::q)

theorem division (p x : Rat) (xs : List Rat) :
    poly x xs = (divide p xs).1 + (x+p)*poly x (divide p xs).2 := by
  induction xs with
  | nil => simp [poly,divide] <;> grind
  | cons a xs ih =>
    cases xs with
    | nil => simp [poly,divide] <;> grind
    | cons b ys =>
      rw [poly,divide]
      change a + x*poly x (b::ys) =
        a-p*(divide p (b::ys)).1 +
        (x+p)*((divide p (b::ys)).1+x*poly x (divide p (b::ys)).2)
      rw [ih]
      grind

theorem twoPoles (x p q : Rat) :
    (x+p)-(x+q) = p-q ∧ (x+p)*(x+p) = (x+p)^2 := by grind

theorem parity (n : Nat) :
    ((-1 : Rat)^(2*n)=1) ∧ ((-1 : Rat)^(2*n+1) = -1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp [Rat.pow_succ, ih.2] <;> grind

/-- A product-rule step after clearing the denominator 1-R. -/
theorem radial (q h R : Rat) :
    2*(q*R*(1-R)+h*R^2) = 2*q*R*(1-R)+2*h*R^2 := by grind

/-- The two recurrences used to split A^p/(b+a*A), after clearing
A's negative powers when necessary. -/
theorem linearFactor (A a b : Rat) :
    a*A = (b+a*A)-b ∧ b = (b+a*A)-a*A := by grind

/-- Integration by parts with a constant at each cutoff. The analytic
boundary evaluation and the two derivative expansions are the inputs. -/
theorem ibp (I v inv hi lo l r : Rat)
    (unit : v*inv=1) (primitive : v*I+l+r=hi-lo) :
    I = inv*((hi-lo)-l-r) := by
  have := congrArg (fun z => z*I) unit
  have := congrArg (fun z => inv*z) primitive
  grind

/-- Splitting a density into a finite list preserves every linear
constant-part functional. Include all boundary contributions in value. -/
def total {α : Type} (value : α → Rat) : List (Rat × α) → Rat
  | [] => 0
  | (w,a)::xs => w*value a + total value xs

theorem replacement {α β : Type} (value : α → Rat) (after : β → Rat)
    (split : α → List (Rat × β))
    (localProof : ∀ a, value a = total after (split a)) (xs : List (Rat × α)) :
    total value xs = total (fun a => total after (split a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨w,a⟩ := x
    rw [total,total,localProof,ih]

/-- Li_2(1/2), Li_3(1/2) and the two integrals of products of logs. -/
theorem logs (L Z₂ Z₃ A B C : Rat)
    (li₂ : 2*A=Z₂-L^2)
    (li₃ : 2*B=7*Z₃/4-Z₂*L+L^3/3)
    (product : 2*C+2*Z₃+(L^3/3+2*Z₃-L^3-2*L*A-2*B)=Z₃) :
    L^3/3+2*Z₃-L^3-2*L*A-2*B = Z₃/4 ∧ C = -5*Z₃/8 := by
  have := congrArg (fun t => L*t) li₂
  grind

/-- Complementary terms from the mixed-sign pair can be used without
knowing the two separate alternating sums. -/
theorem periods (z₂ z₃ log r l a b c d e f g w u v : Rat)
    (mix : u-v=5*z₃/8) (cancel : l+w=0) :
    r+l*log+w*log-a*z₂-b*(z₂/2)-c*z₃+d*(3*z₃/4)-e*z₃+f*(z₃/8)+g*u-g*v =
      r+(-a-b/2)*z₂+(-c+3*d/4-e+f/8+5*g/8)*z₃ := by
  have := congrArg (fun t => g*t) mix
  have := congrArg (fun t => log*t) cancel
  grind

end Bulk
