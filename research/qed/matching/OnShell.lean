import Std

/-! The N=0 part of Adkins, Mitchell and Turan (86), before summing the
three master terms. All master values are inputs. Arithmetic is checked
in any characteristic zero field, with no numerical evaluations. -/
set_option autoImplicit false
namespace QED.OnShell

variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

/-- Ordinary power series through degree four, including the endpoints. -/
structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

def plus (x y : Five K) : Five K :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d, x.e+y.e⟩

def times (x y : Five K) : Five K :=
  ⟨x.a*y.a, x.a*y.b + x.b*y.a, x.a*y.c + x.b*y.b + x.c*y.a,
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a,
   x.a*y.e + x.b*y.d + x.c*y.c + x.d*y.b + x.e*y.a⟩

def take (f : Nat → K) : Five K := ⟨f 0, f 1, f 2, f 3, f 4⟩

def sumTo (f : Nat → K) : Nat → K
  | 0 => f 0
  | i + 1 => sumTo f i + f (i+1)

omit [Lean.Grind.IsCharP K 0] in
theorem convolution (f g : Nat → K) :
    take (fun i => sumTo (fun j => f j * g (i-j)) i) = times (take f) (take g) := rfl

/-- Cancel ε² and the loop factors G², G=e^(γε)Γ(1+ε). -/
def eMaster (P Z H : K) : Five K :=
  ⟨-3/2,-17/4,-59/8,-4*P/3-65/16,-28*Z+8*H-26*P/3+1117/32⟩

theorem normalize_e (P Z H : K) :
    times ⟨1,0,-P/6,2*Z/3,P*P/120⟩
      ⟨-3/2,-17/4,-P/4-59/8,Z-49*P/24-65/16,
        -151*Z/6-7*P*P/240+8*H-475*P/48+1117/32⟩ =
      eMaster P Z H := by
  simp only [times,eMaster,Five.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> grind

/-- The order-four input never contributes because its prefactor has
no constant term. -/
def dMaster (P Z tail : K) : Five K :=
  ⟨-1/2,-5/4,-P/3-11/8,-5*P/6-4*Z+55/16,tail⟩

theorem normalize_d (P Z tail : K) :
    let out := times ⟨2,-13,27,-18,0⟩ (dMaster P Z tail)
    let num := times ⟨-1,4,0,0,0⟩ (⟨1,0,2*P/3,8*Z,0⟩ : Five K)
    out.a = num.a ∧ out.b = num.b ∧ out.c = num.c ∧ out.d = num.d := by
  simp only [times,dMaster]
  refine ⟨?_,?_,?_,?_⟩ <;> grind

/-- Equation (86), multiplied by 32 ε^4 (1−2ε)^2 and divided by G².
The ε² in each master absorbed its own double pole. -/
def cleared (D E : Five K) : Five K :=
  let a : Five K := ⟨3,-9,0,0,8⟩
  let b := times ⟨0,-2,0,0,0⟩ (times ⟨1,-3,2,0,0⟩ (⟨4,-5,-6,8,0⟩ : Five K))
  let c := times ⟨1,1,0,0,0⟩ (times ⟨1,-6,12,-8,0⟩ (⟨2,1,-2,0,0⟩ : Five K))
  plus a (plus (times b D) (times c E))

def encode (x : Five K) : Five K := times ⟨32,-128,128,0,0⟩ x

theorem encode_injective (x y : Five K) (h : encode x = encode y) : x = y := by
  cases x
  cases y
  simp only [encode,times,Five.mk.injEq] at *
  grind

/-- This includes the cancellations of both spurious leading poles. -/
theorem mass_reduction (P Z H tail : K) (x : Five K)
    (hx : encode x = cleared (dMaster P Z tail) (eMaster P Z H)) :
    x = ⟨0,0,9/32,45/64,199/128-3*Z/4-5*P/16+H/2⟩ := by
  apply encode_injective
  rw [hx]
  simp only [encode,cleared,dMaster,eMaster,plus,times,Five.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> grind

/-- Expansion in the alternative scale of (90) would give a different
finite term without the ε² part of G^(-2). -/
theorem scale_conversion (P Z H : K) :
    (199/128-3*Z/4-17*P/64+H/2) - (9/32)*(P/6) =
      199/128-3*Z/4-5*P/16+H/2 := by grind

end QED.OnShell
