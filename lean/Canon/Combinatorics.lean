import Std

/-! Finite lists of types and Pascal coefficients shared by the counting algorithms. -/

namespace Canon

theorem nodup_eraseDups {T : Type} [DecidableEq T] (xs : List T) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a t =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], nodup_eraseDups _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The number of subsets of size `a` of a set with `n` members. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, a + 1 => binomial n a + binomial n (a + 1)

theorem binomial_zero {n a : Nat} (h : n < a) : binomial n a = 0 := by
  induction n generalizing a with
  | zero => cases a with
    | zero => omega
    | succ a => rfl
  | succ n ih => cases a with
    | zero => omega
    | succ a => rw [binomial, ih (by omega), ih (by omega)]

/-- Mark one selected point, choosing it either before or after the subset. -/
theorem binomial_point (n k : Nat) :
    binomial (n+1) (k+1) * (k+1) = (n+1) * binomial n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binomial]
  | succ n ih =>
    rw [binomial, Nat.add_mul, ih k]
    cases k with
    | zero => simp [binomial, Nat.add_comm]
    | succ k =>
      rw [show binomial (n+1) (k+1) * (k+1+1) =
            (n+1) * binomial n k + binomial (n+1) (k+1) by
          rw [Nat.mul_succ, ih]]
      rw [Nat.succ_mul (n+1), binomial, Nat.mul_add]
      ac_rfl

theorem binomial_next (n k : Nat) :
    binomial n (k+1) * (k+1) = binomial n k * (n-k) := by
  have h := binomial_point n k
  rw [binomial, Nat.add_mul, Nat.mul_succ, Nat.succ_mul, Nat.mul_comm n] at h
  rw [Nat.mul_sub]
  omega

end Canon
