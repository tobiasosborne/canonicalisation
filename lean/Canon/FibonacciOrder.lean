import Canon.FibonacciField
import Canon.FibonacciMarkov

/-!
The braid group acts on three Fibonacci strands through an infinite group. The
braid σ₁σ₂⁻¹ has determinant 1 and trace a² on the paths of total charge τ. The
traces of its powers are integers p + q(-a) with q > 0, so no power is the
identity. The integers p and q depend only on a² + a = 1, so one proof covers both
gauge classes over every commutative ring that contains the integers.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K] {z : K}

/-- The two paths τ, 1, τ and τ, τ, τ. -/
def through (y : Charge) : Path 3 := ((((),tau),y),tau)

theorem block_mul {A B : Matrix K 3} (a : Supported A) (x y : Charge) :
    mul A B (through x) (through y) = A (through x) (through one) * B (through one) (through y) +
      A (through x) (through tau) * B (through tau) (through y) := by
  have off (r : Path 3) (h : ¬(Legal r ∧ last r = tau)) : A (through x) r = 0 :=
    a _ _ fun k => h ⟨k.2.1, k.2.2.symm⟩
  have e1 := off ((((),one),one),one) (by simp [Legal, last, fuse])
  have e2 := off ((((),one),one),tau) (by simp [Legal, last, fuse])
  have e3 := off ((((),one),tau),one) (by simp [Legal, last, fuse])
  have e4 := off ((((),one),tau),tau) (by simp [Legal, last, fuse])
  have e5 := off ((((),tau),one),one) (by simp [Legal, last, fuse])
  have e6 := off ((((),tau),tau),one) (by simp [Legal, last, fuse])
  change (A _ ((((),one),one),one) * _ + A _ ((((),one),one),tau) * _ +
    (A _ ((((),one),tau),one) * _ + A _ ((((),one),tau),tau) * _)) +
    (A _ ((((),tau),one),one) * _ + A _ (through one) * B (through one) _ +
    (A _ ((((),tau),tau),one) * _ + A _ (through tau) * B (through tau) _)) = _
  rw [e1, e2, e3, e4, e5, e6]
  grind

/-- The trace on total charge τ. -/
def blockTrace (A : Matrix K 3) : K :=
  A (through one) (through one) + A (through tau) (through tau)

/-- The braid σ₁σ₂⁻¹. -/
def twine : Word := [(0,true),(1,false)]

theorem twine_first (x y : Charge) : gen z 3 (0,true) (through x) (through y) =
    if x = y then (if x = one then z*z else -z) else 0 := by
  cases x <;> cases y <;>
    simp [gen, through, widen, cross, act, entry, last, Legal, fuse, table, braid] <;> grind

theorem twine_second (x y : Charge) : gen z 3 (1,false) (through x) (through y) =
    entry (parameter z) (braid (z*z*z*z)) tau x y tau := by
  have l : Legal (n := 1) ((),tau) := ⟨trivial, List.mem_singleton.mpr rfl⟩
  have e : gen z 3 (1,false) = uncross z 1 := rfl
  rw [e]
  simp only [uncross, act, through]
  exact ite_eq_left ⟨rfl, rfl, l⟩

theorem twine_entry (h : Fifth z) (x y : Charge) :
    eval z 3 twine (through x) (through y) =
      (if x = one then z*z else -z) * value (z*z*z*z) tau x y tau := by
  have e : eval z 3 twine = mul (gen z 3 (0,true)) (gen z 3 (1,false)) := eval_pair 3 _ _
  have v := entry_value h.mirror
  rw [parameter_mirror h] at v
  rw [e, block_mul (gen_supported _ _)]
  simp only [twine_first, twine_second, v]
  cases x <;> simp <;> grind

/-- The determinant restricted to total charge τ. -/
def blockDet (A : Matrix K 3) : K :=
  A (through one) (through one) * A (through tau) (through tau) -
  A (through one) (through tau) * A (through tau) (through one)

theorem determinant_twine (h : Fifth z) : blockDet (eval z 3 twine) = 1 := by
  have p := h.power
  simp only [blockDet, twine_entry h, value]
  unfold Fifth at h
  simp
  grind

/-- The matrix M of the braid satisfies M² = a² M - 1 on the block, so the traces
of M^k A satisfy a linear recurrence. -/
theorem twine_recurrence (h : Fifth z) (A : Matrix K 3) :
    blockTrace (mul (eval z 3 twine) (mul (eval z 3 twine) A)) =
      parameter z * parameter z * blockTrace (mul (eval z 3 twine) A) - blockTrace A := by
  have s : Supported (eval z 3 twine) := eval_supported 3 _
  have p := h.power
  have trace : eval z 3 twine (through one) (through one) +
      eval z 3 twine (through tau) (through tau) = parameter z * parameter z := by
    simp only [twine_entry h, value, parameter]
    unfold Fifth at h
    simp
    grind
  have determinant := determinant_twine h
  unfold blockDet at determinant
  simp only [blockTrace, block_mul s]
  generalize eval z 3 twine (through one) (through one) = m11 at *
  generalize eval z 3 twine (through one) (through tau) = m12 at *
  generalize eval z 3 twine (through tau) (through one) = m21 at *
  generalize eval z 3 twine (through tau) (through tau) = m22 at *
  rw [← trace]
  clear trace p
  grind

/-! ### Integer traces -/

/-- Coefficients of 1 and -a in the trace of the power k + 1 of the braid. -/
def traces : Nat → Int × Int
  | 0 => (1,1)
  | 1 => (0,3)
  | k+2 =>
    let u := traces (k+1)
    let v := traces k
    (u.1 + u.2 - v.1, u.1 + 2 * u.2 - v.2)

theorem traces_positive (k : Nat) : 0 < (traces k).2 := by
  have : 0 < (traces k).2 ∧ (traces k).2 ≤ (traces (k+1)).2 ∧ 0 ≤ (traces k).1 ∧
      0 ≤ (traces (k+1)).1 ∧ (traces k).1 ≤ (traces (k+1)).1 + (traces (k+1)).2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      simp only [traces]
      omega
  exact this.1

/-- The powers of the braid as words. -/
def powers (n : Nat) : Word := (List.replicate n twine).flatten

theorem eval_powers (n : Nat) :
    eval z 3 (powers (n+1)) = mul (eval z 3 twine) (eval z 3 (powers n)) := by
  rw [powers, List.replicate_succ, List.flatten_cons, eval_append]
  rfl

/-- The trace of the braid is a² in both gauge classes. -/
theorem trace_twine (h : Fifth z) :
    blockTrace (mul (eval z 3 twine) (eval z 3 (powers 0))) = parameter z * parameter z := by
  have e : mul (eval z 3 twine) (eval z 3 (powers 0)) = eval z 3 twine :=
    mul_unit (eval_supported 3 _)
  have p := h.power
  rw [e]
  simp only [blockTrace, twine_entry h, value, parameter]
  unfold Fifth at h
  simp
  grind

theorem block_unit : blockTrace (unit (K := K) 3) = 2 := by
  have l (x : Charge) : Legal (through x) :=
    ⟨⟨⟨trivial, List.mem_singleton.mpr rfl⟩, by cases x <;> decide⟩, by cases x <;> decide⟩
  simp only [blockTrace, unit, l]
  simp
  grind

theorem trace_powers (h : Fifth z) : (k : Nat) → blockTrace (eval z 3 (powers (k+1))) =
    ((traces k).1 : K) + ((traces k).2 : K) * (-parameter z)
  | 0 => by
    have r := h.root
    rw [eval_powers, trace_twine h]
    simp [traces, Ring.intCast_one]
    grind
  | 1 => by
    have r := h.root
    rw [eval_powers, eval_powers, twine_recurrence h, ← eval_powers, eval_powers,
      trace_twine h]
    change _ - blockTrace (unit 3) = _
    rw [block_unit]
    have three : ((3 : Int) : K) = 3 := Ring.intCast_ofNat 3
    simp [traces, Ring.intCast_zero, three]
    grind
  | k+2 => by
    have r := h.root
    have u := trace_powers h k
    have v := trace_powers h (k+1)
    rw [eval_powers, eval_powers, twine_recurrence h, ← eval_powers, u, v]
    have two : ((2 : Int) : K) = 2 := Ring.intCast_ofNat 2
    simp only [traces, Ring.intCast_sub, Ring.intCast_add, Ring.intCast_mul, two]
    generalize ((traces k).1 : K) = p
    generalize ((traces k).2 : K) = q
    generalize ((traces (k+1)).1 : K) = p'
    generalize ((traces (k+1)).2 : K) = q'
    clear u v
    grind

/-- No positive power of σ₁σ₂⁻¹ has the trace of the identity on total charge τ. -/
theorem trace_ne_two (h : Fifth z) (zero : ∀ n : Int, (n : K) = 0 → n = 0) (k : Nat) :
    blockTrace (eval z 3 (powers (k+1))) ≠ 2 := by
  intro same
  have t := trace_powers h k
  rw [same] at t
  have r := h.root
  have positive := traces_positive k
  generalize (traces k).1 = p at t
  generalize (traces k).2 = q at t positive
  -- The relation p - 2 = qa gives (p - 2)² + (p - 2)q = q².
  have relation : (p - 2) * (p - 2) + (p - 2) * q - q * q = 0 := by
    apply zero
    have two : ((2 : Int) : K) = 2 := Ring.intCast_ofNat 2
    simp only [Ring.intCast_sub, Ring.intCast_add, Ring.intCast_mul, two]
    generalize (p : K) = p at t ⊢
    generalize (q : K) = q at t ⊢
    have e : p - 2 = q * parameter z := by grind
    rw [e]
    clear t e
    grind
  have square : (2 * (p - 2) + q) * (2 * (p - 2) + q) = 5 * (q * q) := by grind
  have e := five_descent q.natAbs (2 * (p - 2) + q).natAbs (by
    have e1 := Int.natAbs_mul_self (a := 2 * (p - 2) + q)
    have e2 := Int.natAbs_mul_self (a := q)
    apply Int.ofNat.inj
    simp only [Int.ofNat_eq_natCast, Int.natCast_mul] at e1 e2 ⊢
    rw [e1, e2]
    exact square)
  omega

/-- No power of σ₁σ₂⁻¹ acts as the identity if the integers embed into K. -/
theorem infinite_order (h : Fifth z) (zero : ∀ n : Int, (n : K) = 0 → n = 0) (k : Nat) :
    eval z 3 (powers (k+1)) ≠ unit 3 := by
  intro same
  apply trace_ne_two h zero k
  rw [same, block_unit]

end Canon.Fibonacci
