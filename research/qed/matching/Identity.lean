import Std

/-! A deterministic identity test over ℤ[x]. Evaluate once beyond a certified
bound on *every* coefficient of the difference. Only the soundness proof
uses the expanded polynomial. Replay needs unbounded integer arithmetic. -/
set_option autoImplicit false
namespace QED.Identity

private abbrev Poly := List Int

private def add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: add p q

private def scale (a : Int) : Poly → Poly
  | [] => []
  | b :: p => (a*b) :: scale a p

private def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (scale a q) (0 :: mul p q)

private def norm : Poly → Nat
  | [] => 0
  | a :: p => a.natAbs + norm p

private theorem norm_add (p q : Poly) : norm (add p q) ≤ norm p + norm q := by
  induction p generalizing q with
  | nil => simp [add, norm]
  | cons a p ih =>
    cases q with
    | nil => simp [add, norm]
    | cons b q =>
      have := Int.natAbs_add_le a b
      have := ih q
      simp only [add, norm]
      omega

private theorem norm_scale (a : Int) (p : Poly) : norm (scale a p) = a.natAbs * norm p := by
  induction p <;> simp [scale, norm, Int.natAbs_mul, Nat.mul_add, *]

private theorem norm_mul (p q : Poly) : norm (mul p q) ≤ norm p * norm q := by
  induction p with
  | nil => simp [mul,norm]
  | cons a p ih =>
    apply Nat.le_trans (norm_add _ _)
    simp only [norm, norm_scale, Int.natAbs_zero, Nat.zero_add, Nat.add_mul]
    exact Nat.add_le_add_left ih _

variable {K : Type} [Lean.Grind.CommRing K]
open Lean.Grind.Ring
attribute [local instance] Lean.Grind.Ring.intCast

private def val (x : K) : Poly → K
  | [] => 0
  | a :: p => (Int.cast a : K) + x * val x p

private theorem val_add (x : K) (p q : Poly) : val x (add p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp only [add,val]; grind
  | cons a p ih =>
    cases q with
    | nil => simp only [add,val]; grind
    | cons b q => simp only [add,val,intCast_add,ih]; grind

private theorem val_scale (x : K) (a : Int) (q : Poly) :
    val x (scale a q) = (Int.cast a : K) * val x q := by
  induction q <;> simp only [scale,val,intCast_mul, *] <;> grind

private theorem val_mul (x : K) (p q : Poly) :
    val x (mul p q) = val x p * val x q := by
  induction p <;> simp only [mul,val_add,val_scale,val,intCast_zero, *] <;> grind

/-- Dominant-base lemma. A nonzero least coefficient cannot be divisible by b. -/
private theorem unpack (b : Int) (p : Poly) (h : norm p < b.natAbs)
    (zero : val b p = 0) (x : K) : val x p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [norm] at h
    change a + b * val b p = 0 at zero
    have div : b ∣ a := ⟨-val b p, by rw [Int.mul_neg]; omega⟩
    have az := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by omega)
    have bz : b ≠ 0 := Int.natAbs_pos.mp (by omega)
    have tail : val b p = 0 := (Int.mul_eq_zero.mp (show b * val b p = 0 by omega)).resolve_left bz
    simp only [val,az,intCast_zero,ih (by omega) tail]
    grind

inductive Formula
  | lit (n : Int)
  | var
  | plus (p q : Formula)
  | times (p q : Formula)

namespace Formula

def eval (x : K) : Formula → K
  | lit n => (Int.cast n : K)
  | var => x
  | plus p q => eval x p + eval x q
  | times p q => eval x p * eval x q

def bound : Formula → Nat
  | lit n => n.natAbs
  | var => 1
  | plus p q => bound p + bound q
  | times p q => bound p * bound q

private def expand : Formula → Poly
  | lit n => [n]
  | var => [0,1]
  | plus p q => add (expand p) (expand q)
  | times p q => mul (expand p) (expand q)

private theorem sound (p : Formula) (x : K) : val x p.expand = p.eval x := by
  induction p <;> simp only [expand,val_add,val_mul,val,intCast_zero,intCast_one,eval, *] <;> grind

private theorem estimate (p : Formula) : norm p.expand ≤ p.bound := by
  induction p with
  | lit n => simp [expand,norm,bound]
  | var => simp [expand,norm,bound]
  | plus p q hp hq => exact Nat.le_trans (norm_add _ _) (Nat.add_le_add hp hq)
  | times p q hp hq => exact Nat.le_trans (norm_mul _ _) (Nat.mul_le_mul hp hq)

def check (p : Formula) : Bool := decide (p.eval (Int.ofNat (p.bound+1)) = 0)

theorem check_iff (p : Formula) : p.check = true ↔ ∀ x : Int, p.eval x = 0 := by
  simp only [check,decide_eq_true_eq]
  constructor
  · intro h x
    rw [← sound] at h ⊢
    exact unpack _ _ (Nat.lt_succ_of_le p.estimate) h x
  · intro h; exact h _

theorem certificate (p : Formula) (h : p.check = true) (x : K) : p.eval x = 0 := by
  simp only [check,decide_eq_true_eq,← sound] at h ⊢
  exact unpack _ _ (Nat.lt_succ_of_le p.estimate) h x

end Formula
end QED.Identity
