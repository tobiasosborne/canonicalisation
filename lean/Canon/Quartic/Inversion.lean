import Canon.QuarticCheck.Global

/-!
# Reading a frequency coefficient from the values

A function on the choices of splits is a combination of `2 ^ n` characters.
Here the coefficient at one frequency is written as an explicit weighted sum
of the values. Conjugating the weights gives the complementary frequency, so
a rational function has conjugate coefficients there.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck

variable {n : Nat} {F : Type} [Field F]

/-- All choices of splits. -/
def choices : (n : Nat) → List (Fin n → Fin 3)
  | 0 => [fun v => v.elim0]
  | n + 1 => (choices n).flatMap fun y => [snoc y 0, snoc y 1, snoc y 2]

theorem mem_choices (x : Fin n → Fin 3) : x ∈ choices n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun v => v.elim0)
  | succ n ih =>
    refine List.mem_flatMap.mpr ⟨fun v => x v.castSucc, ih _, ?_⟩
    have e := snoc_eta x
    generalize x (Fin.last n) = a at e
    generalize (fun v : Fin n => x v.castSucc) = y at e ⊢
    subst e
    match a with
    | 0 | 1 | 2 => simp

theorem lsum_choices (f : (Fin (n + 1) → Fin 3) → F) :
    lsum (choices (n + 1)) f =
      lsum (choices n) fun y => f (snoc y 0) + f (snoc y 1) + f (snoc y 2) := by
  rw [choices]
  induction choices n with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, lsum_append, ih, lsum_cons]
    simp only [lsum_cons, lsum_nil]
    grind

/-- The unnormalised coefficient at the frequency `e`. -/
def analyse (w : F) (n e : Nat) (f : (Fin n → Fin 3) → F) : F :=
  lsum (choices n) fun x => rot w (-phase n e x) * f x

variable {w : F} (hw : Root w)
include hw

/-- Orthogonality of the characters, proved one vertex at a time. -/
theorem analyse_synth (n : Nat) : ∀ (c : Nat → F) {e : Nat}, e < 2 ^ n →
    analyse w n e (synth w n c) = 3 ^ n * c e := by
  induction n with
  | zero =>
    intro c e he
    have e0 : e = 0 := by simpa using he
    subst e0
    simp only [analyse, choices, synth, phase, Nat.pow_zero, List.range_one, lsum_cons, lsum_nil,
      List.finRange_zero, show (-0 : Fin 3) = 0 from rfl, rot, ite_true]
    grind
  | succ n ih =>
    intro c e he
    have s := hw.sum
    have cu := hw.cube
    rw [analyse, lsum_choices]
    by_cases low : e < 2 ^ n
    · rw [show (3 : F) ^ (n + 1) * c e = 3 * (3 ^ n * c e) by grind, ← ih c low, analyse, ← lsum_mul]
      refine lsum_congr fun y _ => ?_
      simp only [synth_snoc hw, phase_snoc, Nat.testBit_lt_two_pow low, signed, Bool.false_eq_true,
        ite_false]
      generalize phase n e y = p
      generalize synth w n c y = A
      generalize synth w n (fun e => c (2 ^ n + e)) y = B
      match p with
      | 0 | 1 | 2 => simp [rot] <;> grind
    · have lt : e - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at he; omega
      have split : e = 2 ^ n + (e - 2 ^ n) := by omega
      generalize e - 2 ^ n = d at lt split
      subst split
      rw [show (3 : F) ^ (n + 1) * c (2 ^ n + d) = 3 * (3 ^ n * c (2 ^ n + d)) by grind,
        ← ih (fun e => c (2 ^ n + e)) lt, analyse, ← lsum_mul]
      refine lsum_congr fun y _ => ?_
      simp only [synth_snoc hw, phase_snoc, phase_high, Nat.testBit_two_pow_add_eq,
        Nat.testBit_lt_two_pow lt, signed, Bool.not_false, ite_true]
      generalize phase n d y = p
      generalize synth w n c y = A
      generalize synth w n (fun e => c (2 ^ n + e)) y = B
      match p with
      | 0 | 1 | 2 => simp [rot] <;> grind

theorem three_pow_ne_zero (n : Nat) : (3 : F) ^ n ≠ 0 := by
  induction n with
  | zero => intro h; exact Field.zero_ne_one (α := F) (by grind)
  | succ n ih =>
    intro h
    have : (3 : F) ^ n * 3 = 0 := by grind
    rcases Field.of_mul_eq_zero this with h | h
    · exact ih h
    · exact hw.three h

/-- A function with vanishing vertex sums is recovered from its coefficients. -/
theorem synth_analyse (n : Nat) {f : (Fin n → Fin 3) → F} (hf : Bianchi f) (x : Fin n → Fin 3) :
    f x = synth w n (fun e => ((3 : F) ^ n)⁻¹ * analyse w n e f) x := by
  obtain ⟨c, hc⟩ := synth_onto hw n hf
  have ef : f = synth w n c := funext hc
  clear hf hc
  subst ef
  refine lsum_congr fun e he => ?_
  dsimp only
  rw [analyse_synth hw n c (List.mem_range.mp he)]
  have := Field.mul_inv_cancel (three_pow_ne_zero hw n)
  grind

omit hw in
/-- Complementing all digits negates the exponent. -/
theorem phase_complement (e : Nat) (he : e < 2 ^ n) (x : Fin n → Fin 3) :
    phase n (2 ^ n - 1 - e) x = -phase n e x := by
  have neg (l : List (Fin n)) (f : Fin n → Fin 3) : (lsum l fun v => -f v) = -lsum l f := by
    induction l with
    | nil => exact (show (0 : Fin 3) = -0 from rfl)
    | cons v l ih => rw [lsum_cons, lsum_cons, ih]; grind
  rw [phase, phase, ← neg]
  refine lsum_congr fun v _ => ?_
  rw [show 2 ^ n - 1 - e = 2 ^ n - (e + 1) by omega, Nat.testBit_two_pow_sub_succ he]
  cases e.testBit v <;> simp [signed, v.isLt] <;> grind

end Canon.Quartic.Compact
