import Std

/-! Checking enclosures for the two successive loop ratios. Real analysis
enters through explicit elementary series with controlled remainders.
The finite inequalities hold over any linearly ordered field. -/
set_option autoImplicit false

namespace QED.Growth
open Lean.Grind
open Lean.Grind.OrderedRing

variable {K : Type} [Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

theorem product {x y a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) : a*b ≤ x*y := by
  have t := mul_le_mul_of_nonneg_right hx hb
  have s := mul_le_mul_of_nonneg_left hy (Order.le_trans ha hx)
  exact Order.le_trans t s

theorem quotient {num den lo hi a b : K}
    (hd : 0 < den) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (da : a ≤ den) (db : den ≤ b)
    (l : lo*b ≤ num) (u : num ≤ hi*a) :
    lo ≤ num/den ∧ num/den ≤ hi := by
  have hd' : den ≠ 0 := by grind
  have hm : num/den*den = num := Field.div_mul_cancel hd'
  rw [← Field.IsOrdered.mul_le_mul_iff_of_pos_right hd,
      ← Field.IsOrdered.mul_le_mul_iff_of_pos_right (a := num/den) hd, hm]
  exact ⟨Order.le_trans (mul_le_mul_of_nonneg_left db hlo) l,
    Order.le_trans u (mul_le_mul_of_nonneg_left da hhi)⟩

/-- Normalise by the alternating one-loop coefficient *before* taking
bounds. p ≥ 0, z ≥ 0 and h ≤ 0 are checked on each row. -/
theorem three {P Z L pa pb za zb la lb r z p h lo hi : K}
    (hp : 0 < pa) (hl : 0 ≤ la)
    (pp : pa ≤ P) (pq : P ≤ pb) (zp : za ≤ Z) (zq : Z ≤ zb)
    (lp : la ≤ L) (lq : L ≤ lb)
    (hz : 0 ≤ z) (ht : 0 ≤ p) (hu : h ≤ 0)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (low : lo*(pb*pb) ≤ r+z*za+p*pa+h*(pb*lb))
    (high : r+z*zb+p*pb+h*(pa*la) ≤ hi*(pa*pa)) :
    lo ≤ (r+z*Z+p*P+h*(P*L))/(P*P) ∧ (r+z*Z+p*P+h*(P*L))/(P*P) ≤ hi := by
  have hp0 : 0 ≤ pa := by grind
  have hp' : 0 < P := by grind
  have hp1 : 0 ≤ P := Order.le_trans hp0 pp
  have hl1 : 0 ≤ L := Order.le_trans hl lp
  have hla := mul_le_mul_of_nonpos_left (product hp0 hl pp lp) hu
  have hlb := mul_le_mul_of_nonpos_left (product hp1 hl1 pq lq) hu
  have hza := mul_le_mul_of_nonneg_left zp hz
  have hzb := mul_le_mul_of_nonneg_left zq hz
  have hpa := mul_le_mul_of_nonneg_left pp ht
  have hpb := mul_le_mul_of_nonneg_left pq ht
  apply quotient (mul_pos hp' hp') hlo hhi (product hp0 hp0 pp pp)
    (product hp1 hp1 pq pq) <;> grind

/-- A weight of either sign picks its endpoint of an enclosure. -/
theorem weighted {w x a b : K} (ha : a ≤ x) (hb : x ≤ b) :
    (0 ≤ w → w*a ≤ w*x ∧ w*x ≤ w*b) ∧ (w ≤ 0 → w*b ≤ w*x ∧ w*x ≤ w*a) :=
  ⟨fun h => ⟨mul_le_mul_of_nonneg_left ha h, mul_le_mul_of_nonneg_left hb h⟩,
   fun h => ⟨mul_le_mul_of_nonpos_left hb h, mul_le_mul_of_nonpos_left ha h⟩⟩

/-- A Pauli term k*s beside the mass m has anomalous moment a=2mk in the
squared operator. If s vanishes on one chirality only one factor of the
mass is shifted, and the moment enters with half its weight. -/
theorem pauli (m k s a : K) (h : a = 2*m*k) :
    (m+k*s)*(m+k*s) = m*m + a*s + k*k*(s*s) ∧
    2*((m+k*s)*m) = 2*(m*m) + a*s := by
  constructor <;> grind

/-- Second order of cos(πa) at a=α/2π, in units (απ)². -/
theorem moment_shift (p e : K) (hp : p ≠ 0) (he : e ≠ 0) :
    -(p*p)/2*((e/(2*p))*(e/(2*p)))/((e*p)*(e*p)) = -1/(8*(p*p)) := by grind

/-- A finite geometric identity at any point in the unit cube. -/
def cubeSum (t : K) : Nat → K
  | 0 => 0
  | n+1 => cubeSum t n + ((1-t)/2)^n / 2

theorem cube_tail (t : K) (n : Nat) :
    (1+t)*cubeSum t n + ((1-t)/2)^n = 1 := by
  induction n with
  | zero => rw [cubeSum, Semiring.pow_zero]; grind
  | succ n ih => rw [cubeSum, Semiring.pow_succ]; grind

/-- Integrating one coordinate by a finite geometric sum lowers the
dimension. No division by the product of the other coordinates. -/
def geom (x : K) : Nat → K
  | 0 => 0
  | n+1 => geom x n + x^n

theorem integrate_step (x : K) (n : Nat) :
    x*geom (1-x) n = 1-(1-x)^n := by
  induction n with
  | zero => rw [geom, Semiring.pow_zero]; grind
  | succ n ih => rw [geom, Semiring.pow_succ]; grind

/-- Finite rational evaluations. The named infinite series and remainder
estimates in the accompanying argument are external analytic inputs. -/
def oddSeries (x : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => oddSeries x n + x^n/(2*(n:Rat)+1)

def atanSum (d : Rat) (m : Nat) := oddSeries (-1/(d*d)) m / d

def logLow : Rat := 2*oddSeries (1/9) 64/3
def logHigh : Rat := logLow + 9/(4*129*3^129)

def piLow : Rat := 16*atanSum 5 40 - 4*atanSum 239 15
def piHigh : Rat := 16*atanSum 5 41 - 4*atanSum 239 14

structure Moments where
  a : Rat
  b : Rat
  sum : Rat

def moments : Nat → Moments
  | 0 => ⟨0,0,0⟩
  | n+1 =>
    let prev := moments n
    let j := (n : Rat)+1
    let a := prev.a + 1/j
    let b := prev.b + a/j
    ⟨a,b,prev.sum + b/(j*2^(n+1))⟩

def zLow : Rat := 4*(moments 180).sum/3
def zHigh : Rat := zLow + 4/(3*2^180)

end QED.Growth
