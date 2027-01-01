import Matching

/-! The crossed rational remainder and the cancellation of the geometric
part of the zeta coefficient. All input relations are explicit definitions
of the forms of the two bare windows. No relation between periods is needed. -/

set_option autoImplicit false
namespace QED.Matching
open Window
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

def weight (n : Nat) : K := 1 / (128 * 4^n)

theorem weight_cancel (n : Nat) : (weight n : K) * (128 * 4^n) = 1 := by
  have pos : (4 : K)^n ≠ 0 := by
    induction n with
    | zero => rw [Lean.Grind.Semiring.pow_zero]; grind
    | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; grind
  have hn : (128 : K) * 4^n ≠ 0 := by grind
  have hi := Lean.Grind.Field.inv_mul_cancel hn
  rw [weight, Lean.Grind.Field.div_eq_mul_inv]
  grind

/-- The factor left by the mass derivative of the leading one-loop term. -/
def slope (n : Nat) (one : Window K) := (4-4*(n : K))*one.a

/-- Raw G and zeta channels of the crossed contribution. -/
def mixedLead (n : Nat) (g : K) : K := -8*4^n - 16*((n:K)+1)*4^n*g
def xZeta (n : Nat) (g banana : K) : K := 8*mixedLead n g + 7*banana

/-- Add both adjacent pairings, then include the finite zeta mass shift. -/
theorem geometric_cancel (n : Nat) (g banana : K) :
    weight n * (2*(32*4^n) + xZeta n g banana) - 3*g/4 =
      7*weight n*banana - ((n:K)+7/4)*g := by
  have hw := weight_cancel (K := K) n
  unfold xZeta mixedLead
  grind

omit [Lean.Grind.IsCharP K 0] in
/-- Remove all three periods from the counterterm, leaving its rational window. -/
theorem mass_periods (n : Nat) (one two : Window K) (P Z H : K) :
    counterterm (n : K) P Z H one two =
      (counterterm (n : K) 0 0 0 one two).add
        ⟨0,0,slope n one * (-3*Z/4 - 5*P/16 + H/2)⟩ := by
  simp only [counterterm,correction,add,mul,scale,m1,m2,slope,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

/-- Pole cancellation is an exact prediction for each crossed pole. -/
theorem pole_iff (n : Nat) (adj x ct : K) :
    weight n * (2*adj+x) + ct = 0 ↔
      x = -(128*4^n)*ct-2*adj := by
  have hw := weight_cancel (K := K) n
  constructor <;> intro hx <;> grind

/-- Local UV contribution of the four triangles, four five-edge regions and
eight nested pairs, divided by 4^n. This is a hypothesis about the singular
part of the raw integral. The algebra below checks its consequences. -/
def localUV (p : K) (one two : Window K) : Window K :=
  let t := (mul ⟨16,-24,4⟩ two)
  let w := (mul ⟨6,-7,9/2⟩ (mul ⟨p,-2,0⟩ one))
  (t.add (w.scale (-1))).scale 4

def xDouble (p : K) (one : Window K) := 24*p*one.a
def xSimple (p : K) (one : Window K) (f : K) :=
  64*f + 20*p*one.a - 48*one.a + 24*p*one.b
def aDouble (p : K) (one : Window K) := (18*p-12)*p*one.a
def aSimple (p : K) (one : Window K) (f : K) :=
  (48*p-32)*f + (48*p-151)*p*one.a + 24*one.a + (18*p-12)*p*one.b

theorem local_poles (p : K) (one two : Window K) (f : K)
    (pole : two.a = 3*p*one.a/4)
    (match2 : two.b = f + (p-3/2)*one.a + 3*p*one.b/4) :
    (localUV p one two).a = xDouble p one ∧
    (localUV p one two).b = xSimple p one f := by
  simp only [localUV, add, mul, scale, pole, match2, xDouble, xSimple]
  constructor <;> grind

/-- An independent residual test on the adjacent integral follows from
the crossed UV terms and pole cancellation. Both equalities are necessary
and sufficient, without assumptions on either rational finite part. -/
theorem adjacent_iff (p P Z H : K) (one two : Window K) (f d s : K)
    (pole : two.a = 3*p*one.a/4)
    (match2 : two.b = f + (p-3/2)*one.a + 3*p*one.b/4) :
    let c := correction ⟨p,-2,0⟩ ⟨p,-4,0⟩ one two m1 (m2 P Z H)
    ((2*d+(localUV p one two).a)/128 + c.a = 0 ∧
      (2*s+(localUV p one two).b)/128 + c.b = 0) ↔
      (d = aDouble p one ∧ s = aSimple p one f) := by
  obtain ⟨hd,hs⟩ := local_poles p one two f pole match2
  obtain ⟨ha,hb⟩ := pole_prediction p P Z H one two f pole match2
  simp only [hd,hs,xDouble,xSimple,aDouble,aSimple]
  constructor <;> intro eq <;> constructor <;> grind

/-- The one remaining scalar is the rational finite part of ABAB.
The crossed poles are fixed by the pole equations above. -/
def remaining (n : Nat) (one two adj : Window K) (x : K) : Window K :=
  let c := counterterm (n : K) 0 0 0 one two
  ⟨-(128*4^n)*c.a-2*adj.a, -(128*4^n)*c.b-2*adj.b, x⟩

def periods (n : Nat) (g banana P Z H : K) : K :=
  (7*weight n*banana - ((n:K)+7/4)*g)*Z + g*(-5*P/16 + H/2)

def offset (n : Nat) (one two adj : Window K) : K :=
  (counterterm (n : K) 0 0 0 one two).c + weight n*(2*adj.c)

/-- Exact assembly conditional on the three scalar projections and the two
pole requirements. The input adj contains only rational slots. -/
theorem assemble (n : Nat) (one two adj : Window K) (x banana P Z H : K) :
    let a := adj.add ⟨0,0,32*4^n*Z⟩
    let b := (remaining n one two adj x).add ⟨0,0,xZeta n (slope n one) banana*Z⟩
    (combine n a b).add (counterterm (n : K) P Z H one two) =
      ⟨0,0,offset n one two adj + weight n*x + periods n (slope n one) banana P Z H⟩ := by
  have hw := weight_cancel (K := K) n
  have hz := geometric_cancel n (slope n one) banana
  rw [mass_periods]
  simp only [combine,remaining,offset,periods,add,scale,Window.mk.injEq]
  rw [← weight]
  refine ⟨?_,?_,?_⟩ <;> grind

end QED.Matching
