import Canon.Bar
import Canon.FusionGauge
import Canon.Ising

/-! Compatibility of the pointed, fusion and crossed forgetful maps. -/

namespace Canon.Category
open Lean.Grind Composition Pointed
variable {G X P : Type} [IntModule P]

/-- Pull a left symmetry action back along inversion. -/
def pull (B : Group G) (rho : G → X → X)
    (unit : ∀ x, rho B.one x = x)
    (law : ∀ g h x, rho (B.mul g h) x = rho g (rho h x)) :
    RightAction B X where
  act x g := rho (B.inv g) x
  act_one x := by
    have inv : B.inv B.one = B.one := by
      rw [← B.mul_one (B.inv B.one), B.inv_mul]
    rw [inv, unit]
  act_mul x g h := by
    have inv : B.mul (B.inv h) (B.inv g) = B.inv (B.mul g h) := by
      have left : B.mul (B.mul (B.inv h) (B.inv g)) (B.mul g h) = B.one := by
        rw [B.mul_assoc, ← B.mul_assoc (B.inv g), B.inv_mul, B.one_mul, B.inv_mul]
      rw [← B.one_mul (B.inv (B.mul g h)), ← left, B.mul_assoc (B.mul (B.inv h) (B.inv g)), B.mul_inv, B.mul_one]
    rw [← law, inv]

variable {K : Group G}

/-- A symmetry gauge rephases transporter arrows by its inverse. -/
theorem symmetry_gauge (A : RightAction K X) (η : X → G → G → P) (γ : X → G → P)
    (x : X) (g h : G) :
    γ x (K.mul g h) - (γ (A.act x g) h + γ x g) + η x g h =
    η x g h + d₁ A (fun x g => -γ x g) x g h := by
  unfold d₁
  grind

/-- Grade constraints on ab, bc, cd suffice to pull the same phase out
of each path in a pentagon. No commutativity of G is needed. -/
theorem twist (ω : G → G → G → P) (closed : ∀ a b c d, d₃ K ω a b c d = 0)
    {a b c d e j g : G} (ab : e = K.mul a b) (bc : j = K.mul b c) (cd : g = K.mul c d) :
    ω e c d + ω a b g = ω a b c + ω a j d + ω b c d := by
  have := closed a b c d
  unfold d₃ at this
  rw [ab, bc, cd]
  grind

/-- First, second and third characters may be different. The arguments
are x(a), x(b), y(b), y(c), z(c), z(d). -/
theorem cup (a b u c v d : Bool) :
    (((a ^^ b) && c && d) ^^ (a && u && (v ^^ d))) =
    ((a && u && v) ^^ (a && (u ^^ c) && d) ^^ (b && c && d)) := by
  decide +revert +kernel

/-- Real and imaginary coefficients for a + bζ² + cζ⁴ + dζ⁶
in the basis (1,√2,i,i√2), after clearing the factor two. -/
def coordinates (a b c d : Int) : Int × Int × Int × Int := (2*a,b-d,2*c,b+d)

theorem coordinates_injective {a b c d w x y z : Int}
    (h : coordinates a b c d = coordinates w x y z) :
    a = w ∧ b = x ∧ c = y ∧ d = z := by
  simp only [coordinates, Prod.mk.injEq] at h
  omega

/-- The order on the fusion side is (1,ψ,σ+,e,m,σ-), on the crossed
side (1,e,m,ψ,σ+,σ-). -/
def labels : List Nat := [0,3,4,1,2,5]

theorem label_bijection : labels.Perm (List.range 6) := by decide +kernel

end Canon.Category
