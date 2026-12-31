import Matching

/-! The second helicity projection. The common on-shell matching
theorem is specialised to independently generated mixed bare inputs. -/
set_option autoImplicit false
namespace Labelled
open QED.Matching QED.Matching.Window
variable {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]

/-- With polarisation E,F,F,E only pairing (01)(23) survives.
The duality eigenvalues have opposite signs in the two pairs. -/
theorem mixed_frame (x y i : K) (ii : i*i = -1) :
    let a := -2*x*y
    let b := -2*(-x)*(-y)
    8*(a*b) = 32*x^2*y^2 ∧
    8*((-i*a)*(i*b)) = 32*x^2*y^2 ∧
    8*((-i*a)*(-i*b)) = -(32*x^2*y^2) := by
  dsimp only
  grind

/-- All factors include the minus sign from the logarithm.
A and B refer to the scalar and pseudoscalar invariant squared. -/
theorem two_invariants (A B plus mixed : K) :
    (plus = -8*(A-B) ∧ mixed = -8*(A+B)) ↔
      (A = -(plus+mixed)/16 ∧ B = (plus-mixed)/16) := by
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> grind

theorem mixed_units :
    (8/16/32 : Rat) = 1/64 ∧ (8*4/16^2/32 : Rat) = 1/256 ∧
    (8*4^2/16^3/32 : Rat) = 1/1024 ∧
    12*2+27*4+36*8 = (420:Nat) ∧ 9*2+18*4+15*8 = (210:Nat) := by grind

/-- Pole and finite slots of V + p₁ u U. -/
def lowerOS (u₀ u₁ v₁ v₀ : Rat) : Rat × Rat :=
  (v₁+3*u₀, v₀+3*u₁+(4+3/2)*u₀)

theorem lower_controls :
    lowerOS (1/240) (1/240) (-1/80) (-3/320) = (0,5/192) ∧
    lowerOS (-11/720) (-11/720) (11/240) (1411/25920) = (0,-391/5184) ∧
    -((1:Rat)/240-11/720)/16 = 1/1440 ∧ ((1:Rat)/240+11/720)/16 = 7/5760 ∧
    -((5:Rat)/192-391/5184)/16 = (1/1440)*(40/9) ∧
    ((5:Rat)/192+391/5184)/16 = (7/5760)*(1315/252) := by
  simp only [lowerOS, Prod.mk.injEq]
  grind

theorem mixed_ct (P Z H : K) :
    counterterm 2 P Z H ⟨-11/720,-11/720,0⟩ ⟨11/240,1411/25920,-721/77760⟩ =
      ⟨11/160,1109/6912,-2411/34560-11*P/576-11*Z/240+11*H/360⟩ := by
  simp only [counterterm,correction,add,mul,scale,m1,m2,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

/-- Each row is the full directed sum. No additional Wick multiplicity. -/
def mixedBare (Z : K) : Window K :=
  let adjacent : Window K := ⟨-1232/15, -61988/405, -254186/135+40960*Z/27⟩
  let crossed : Window K := ⟨176/15, -4552/405, -4421/24+342371*Z/2160⟩
  (adjacent.add crossed).scale (1/1024)

theorem mixed_bare (Z : K) :
    mixedBare Z = ⟨-11/160,-1109/6912,-2232433/1105920 + 3619171*Z/2211840⟩ := by
  simp only [mixedBare,add,scale,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

def mixedOS (P Z H : K) :=
  -461917/221184 + 703559*Z/442368 - 11*P/576 + 11*H/360

theorem mixed_matching (P Z H : K) :
    add (mixedBare Z)
      (counterterm 2 P Z H ⟨-11/720,-11/720,0⟩ ⟨11/240,1411/25920,-721/77760⟩) =
      ⟨0,0,mixedOS P Z H⟩ := by
  rw [mixed_bare, mixed_ct]
  simp only [add,mixedOS,Window.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem invariant_values (P Z H : K) :
    let plus := 2209/122880 + P/192 + 3727*Z/81920 - H/120
    let mixed := mixedOS P Z H;
    -(plus+mixed)/16 = 286213/2211840 - 452303*Z/4423680 + P/1152 - H/720 ∧
    (plus-mixed)/16 = 1164733/8847360 - 1708583*Z/17694720 + 7*P/4608 - 7*H/2880 := by
  dsimp only [mixedOS]
  constructor <;> grind

end Labelled
