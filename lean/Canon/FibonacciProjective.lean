import Canon.FibonacciOrder

/-!
Projective separation on the two paths of total charge τ. Only this
sector is observed. Comparing the vacuum block would give a phase
reference that need not be available on a fixed-charge register.
-/
namespace Canon.Fibonacci
open Lean.Grind Charge
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K] {z : K}

theorem determinant_mul {A B : Matrix K 3} (a : Supported A) :
    blockDet (mul A B) = blockDet A * blockDet B := by
  simp only [blockDet, block_mul a]
  grind

theorem determinant_powers (h : Fifth z) (n : Nat) :
    blockDet (eval z 3 (powers n)) = 1 := by
  induction n with
  | zero =>
    change blockDet (unit 3) = (1 : K)
    have l (x : Charge) : Legal (through x) :=
      ⟨⟨⟨trivial, List.mem_singleton.mpr rfl⟩, by cases x <;> decide⟩, by cases x <;> decide⟩
    have ne : through one ≠ through tau := by decide
    simp [blockDet, unit, l, ne]
    grind
  | succ n ih =>
    rw [eval_powers, determinant_mul (eval_supported 3 _), ih, determinant_twine h]
    grind

theorem powers_add (m n : Nat) :
    eval z 3 (powers (m+n)) = mul (eval z 3 (powers m)) (eval z 3 (powers n)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact (unit_mul (eval_supported 3 _)).symm
  | succ m ih => rw [Nat.succ_add, eval_powers, ih, eval_powers, mul_assoc']

/-- Two operators on the τ sector differ by at most a common scalar. -/
def Proportional (A B : Matrix K 3) : Prop :=
  ∃ c : K, ∀ x y : Charge, A (through x) (through y) = c * B (through x) (through y)

/-- Both determinants are one, so even over a ring the putative factor
squares to one. Squaring both blocks removes it. -/
private theorem remove_factor {A B : Matrix K 3} (a : Supported A) (b : Supported B)
    (da : blockDet A = 1) (db : blockDet B = 1) (p : Proportional A B) (x y : Charge) :
    mul A A (through x) (through y) = mul B B (through x) (through y) := by
  obtain ⟨c, hc⟩ := p
  have sq : c * c = 1 := by
    calc c * c = c * c * blockDet B := by rw [db]; grind
         _ = blockDet A := by simp only [blockDet, hc]; grind
         _ = 1 := da
  rw [block_mul a, block_mul b]
  simp only [hc]
  grind

/-- Taking the trace after right multiplication by adj(B) cancels B. -/
private theorem cancel_trace {A B : Matrix K 3} (a : Supported A) (db : blockDet B = 1)
    (same : ∀ x y, mul A B (through x) (through y) = B (through x) (through y)) :
    blockTrace A = 2 := by
  let C := mul A B
  calc blockTrace A = blockTrace A * blockDet B := by rw [db]; grind
       _ = C (through one) (through one) * B (through tau) (through tau) -
           C (through one) (through tau) * B (through tau) (through one) +
           C (through tau) (through tau) * B (through one) (through one) -
           C (through tau) (through one) * B (through one) (through tau) := by
            simp only [C, blockTrace, blockDet, block_mul a]
            grind
       _ = 2 * blockDet B := by simp only [C, same, blockDet]; grind
       _ = 2 := by rw [db]; grind

private theorem fixed_exponents (h : Fifth z) (zero : ∀ n : Int, (n : K) = 0 → n = 0)
    {m n : Nat} (le : n ≤ m)
    (same : ∀ x y, eval z 3 (powers m) (through x) (through y) =
      eval z 3 (powers n) (through x) (through y)) : m = n := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨k, hk⟩ : ∃ k, m = k+1+n := ⟨m-n-1, by omega⟩
  subst m
  simp only [powers_add (k+1) n] at same
  exact trace_ne_two h zero k (cancel_trace (eval_supported 3 _) (determinant_powers h n) same)

/-- All nonnegative powers of σ₁σ₂⁻¹ are distinct even up to a common
factor on the two-dimensional sector. -/
theorem projective_powers (h : Fifth z) (zero : ∀ n : Int, (n : K) = 0 → n = 0) (m n : Nat) :
    Proportional (eval z 3 (powers m)) (eval z 3 (powers n)) ↔ m = n := by
  constructor
  · intro p
    have eq := remove_factor (eval_supported 3 _) (eval_supported 3 _)
      (determinant_powers h m) (determinant_powers h n) p
    simp only [← powers_add] at eq
    rcases Nat.le_total (m+m) (n+n) with le | le
    · have := fixed_exponents h zero le (fun x y => (eq x y).symm)
      omega
    · have := fixed_exponents h zero le eq
      omega
  · rintro rfl
    exact ⟨1, fun _ _ => by grind⟩

end Canon.Fibonacci
