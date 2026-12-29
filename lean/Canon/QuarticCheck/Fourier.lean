import Canon.QuarticCheck.Eisenstein

/-!
# Functions of three choices with vanishing partial sums

Each vertex offers three pairings of its slots. The first Bianchi identity
says that summing over the choice at any vertex gives zero. With a cube root
of unity such functions are exactly the combinations of `2 ^ n` characters,
one for each choice of sign at every vertex.
-/

namespace Canon.QuarticCheck

open Lean.Grind

variable {n : Nat} {F : Type} [Field F]

/-- Replace the choice at one vertex. -/
def put (x : Fin n → Fin 3) (v : Fin n) (a : Fin 3) : Fin n → Fin 3 :=
  fun w => if w = v then a else x w

/-- The first Bianchi identity at every vertex. -/
def Bianchi (f : (Fin n → Fin 3) → F) : Prop :=
  ∀ v x, f (put x v 0) + f (put x v 1) + f (put x v 2) = 0

def signed (b : Bool) (a : Fin 3) : Fin 3 := if b then -a else a

/-- The exponent of the character with signs given by the binary digits of `e`. -/
def phase (n e : Nat) (x : Fin n → Fin 3) : Fin 3 :=
  lsum (List.finRange n) fun v => signed (e.testBit v) (x v)

/-- Powers of the chosen cube root of unity. -/
def rot (w : F) (a : Fin 3) : F := if a = 0 then 1 else if a = 1 then w else w * w

/-- The function with the given character coefficients. -/
def synth (w : F) (n : Nat) (c : Nat → F) (x : Fin n → Fin 3) : F :=
  lsum (List.range (2 ^ n)) fun e => c e * rot w (phase n e x)

/-- A primitive cube root of unity in a field where three is invertible. -/
structure Root (w : F) : Prop where
  sum : w * w + w + 1 = 0
  three : (3 : F) ≠ 0

section

variable {w : F} (hw : Root w)
include hw

theorem Root.cube : w * w * w = 1 := by
  have := hw.sum
  grind

theorem Root.diff : (w * w + -w) * (w * w + -w) = -3 := by
  have := hw.sum
  grind

theorem rot_add (a b : Fin 3) : rot w (a + b) = rot w a * rot w b := by
  have h := hw.cube
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 2, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 => simp [rot] <;> grind

theorem rot_ne_zero (a : Fin 3) : rot w a ≠ 0 := by
  intro h
  have e := rot_add hw a (-a)
  rw [h, show a + -a = 0 by match a with | 0 | 1 | 2 => rfl] at e
  simp only [rot, ite_true] at e
  exact Field.zero_ne_one (α := F) (by rw [e]; grind)

/-- Different powers are different. -/
theorem rot_inj {a b : Fin 3} (h : rot w a = rot w b) : a = b := by
  have ne : w ≠ 1 := fun e => hw.three (by have := hw.sum; rw [e] at this; grind)
  have ne0 : w ≠ 0 := fun e => by
    have := hw.sum; rw [e] at this
    exact Field.zero_ne_one (α := F) (by grind)
  have cancel (z : F) (h : w * z = w) : z = 1 := by
    have := Field.mul_inv_cancel ne0
    grind
  have ne2 : w * w ≠ 1 := fun e => by
    have := hw.sum
    have c := hw.cube
    rw [e] at c
    exact ne (by grind)
  have ne3 : w * w ≠ w := fun e => ne (cancel w e)
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 => simp [rot] at h; exact absurd h.symm ne
  | 1, 0 => simp [rot] at h; exact absurd h ne
  | 0, 2 => simp [rot] at h; exact absurd h.symm ne2
  | 2, 0 => simp [rot] at h; exact absurd h ne2
  | 1, 2 => simp [rot] at h; exact absurd h.symm ne3
  | 2, 1 => simp [rot] at h; exact absurd h ne3

theorem rot_sum (b : Bool) :
    rot w (signed b 0) + rot w (signed b 1) + rot w (signed b 2) = 0 := by
  have := hw.sum
  cases b <;> simp [rot, signed] <;> grind

end

/-! ## Splitting off the last vertex -/

/-- Append a choice. -/
def snoc (y : Fin n → Fin 3) (a : Fin 3) : Fin (n + 1) → Fin 3 := Fin.lastCases a y

omit [Field F] in
theorem snoc_eta (x : Fin (n + 1) → Fin 3) : snoc (fun v => x v.castSucc) (x (Fin.last n)) = x := by
  funext v
  cases v using Fin.lastCases <;> simp [snoc]

theorem put_snoc (y : Fin n → Fin 3) (v : Fin n) (a b : Fin 3) :
    put (snoc y b) v.castSucc a = snoc (put y v a) b := by
  funext u
  cases u using Fin.lastCases with
  | last =>
    have : Fin.last n ≠ v.castSucc := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [put, snoc, this]
  | cast u => simp [put, snoc, Fin.ext_iff]

theorem put_last (y : Fin n → Fin 3) (a b : Fin 3) : put (snoc y b) (Fin.last n) a = snoc y a := by
  funext u
  cases u using Fin.lastCases with
  | last => simp [put, snoc]
  | cast u =>
    have : u.castSucc ≠ Fin.last n := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [put, snoc, this]

theorem phase_snoc (e : Nat) (y : Fin n → Fin 3) (a : Fin 3) :
    phase (n + 1) e (snoc y a) = phase n e y + signed (e.testBit n) a := by
  rw [phase, List.finRange_succ_last, lsum_append, lsum_map, lsum_cons, lsum_nil]
  simp only [snoc, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_last]
  rw [phase]
  grind

theorem phase_high (e : Nat) (y : Fin n → Fin 3) : phase n (2 ^ n + e) y = phase n e y :=
  lsum_congr fun v _ => by rw [Nat.testBit_two_pow_add_gt v.isLt]

section

variable {w : F} (hw : Root w)
include hw

theorem synth_snoc (c : Nat → F) (y : Fin n → Fin 3) (a : Fin 3) :
    synth w (n + 1) c (snoc y a) =
      synth w n c y * rot w a + synth w n (fun e => c (2 ^ n + e)) y * rot w (-a) := by
  rw [synth, Nat.pow_succ, Nat.mul_two, List.range_add, lsum_append, lsum_map]
  have low : (lsum (List.range (2 ^ n)) fun e => c e * rot w (phase (n + 1) e (snoc y a))) =
      rot w a * synth w n c y := by
    rw [synth, ← lsum_mul]
    refine lsum_congr fun e he => ?_
    rw [phase_snoc, Nat.testBit_lt_two_pow (List.mem_range.mp he), rot_add hw]
    simp only [signed, Bool.false_eq_true, ite_false]
    grind
  have high : (lsum (List.range (2 ^ n)) fun e =>
      c (2 ^ n + e) * rot w (phase (n + 1) (2 ^ n + e) (snoc y a))) =
      rot w (-a) * synth w n (fun e => c (2 ^ n + e)) y := by
    rw [synth, ← lsum_mul]
    refine lsum_congr fun e he => ?_
    rw [phase_snoc, phase_high, Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (List.mem_range.mp he), rot_add hw]
    simp only [signed, Bool.not_false, ite_true]
    grind
  rw [low, high]
  grind

/-- The coefficients are determined by the function. -/
theorem synth_inj (n : Nat) {c d : Nat → F} (h : ∀ x : Fin n → Fin 3, synth w n c x = synth w n d x) :
    ∀ e, e < 2 ^ n → c e = d e := by
  induction n generalizing c d with
  | zero =>
    intro e he
    have := h fun v => v.elim0
    have e0 : e = 0 := by simpa using he
    subst e0
    simp only [synth, phase, Nat.pow_zero, List.range_one, lsum_cons, lsum_nil, List.finRange_zero,
      rot, ite_true] at this
    grind
  | succ n ih =>
    have both (y : Fin n → Fin 3) : synth w n c y = synth w n d y ∧
        synth w n (fun e => c (2 ^ n + e)) y = synth w n (fun e => d (2 ^ n + e)) y := by
      have h0 := h (snoc y 0)
      have h1 := h (snoc y 1)
      rw [synth_snoc hw, synth_snoc hw] at h0 h1
      simp only [show (-0 : Fin 3) = 0 from rfl, show (-1 : Fin 3) = 2 from rfl, rot, ite_true,
        show ((1 : Fin 3) = 0) = False from by decide, show ((2 : Fin 3) = 0) = False from by decide,
        show ((2 : Fin 3) = 1) = False from by decide, ite_false] at h0 h1
      generalize synth w n c y = A at *
      generalize synth w n d y = A' at *
      generalize synth w n (fun e => c (2 ^ n + e)) y = B at *
      generalize synth w n (fun e => d (2 ^ n + e)) y = B' at *
      have q := Field.mul_inv_cancel hw.three
      have s := hw.diff
      have key : (B + -B') * -3 = 0 := by rw [← s]; grind
      have hB : B = B' := by grind
      exact ⟨by grind, hB⟩
    intro e he
    by_cases low : e < 2 ^ n
    · exact ih (fun y => (both y).1) e low
    · have := ih (fun y => (both y).2) (e - 2 ^ n) (by rw [Nat.pow_succ] at he; omega)
      simp only [show 2 ^ n + (e - 2 ^ n) = e by omega] at this
      exact this

omit hw in
theorem Bianchi.combine {f g h : (Fin n → Fin 3) → F} (hf : Bianchi f) (hg : Bianchi g)
    (hh : Bianchi h) (a b c : F) : Bianchi fun x => a * f x + b * g x + c * h x := fun v x => by
  have := hf v x
  have := hg v x
  have := hh v x
  grind

/-- Every solution of the Bianchi identities is a combination of characters. -/
theorem synth_onto (n : Nat) {f : (Fin n → Fin 3) → F} (hf : Bianchi f) :
    ∃ c, ∀ x, f x = synth w n c x := by
  induction n with
  | zero =>
    refine ⟨fun _ => f fun v => v.elim0, fun x => ?_⟩
    simp only [synth, phase, Nat.pow_zero, List.range_one, lsum_cons, lsum_nil, List.finRange_zero,
      rot, ite_true]
    rw [show x = fun v => v.elim0 from funext fun v => v.elim0]
    grind
  | succ n ih =>
    have slice (a : Fin 3) : Bianchi fun y : Fin n → Fin 3 => f (snoc y a) := fun v y => by
      have := hf v.castSucc (snoc y a)
      simpa only [put_snoc] using this
    let t := (3 : F)⁻¹
    have ht : 3 * t = 1 := Field.mul_inv_cancel hw.three
    obtain ⟨c, hc⟩ := ih ((slice 0).combine (slice 1) (slice 2) t (t * (w * w)) (t * w))
    obtain ⟨d, hd⟩ := ih ((slice 0).combine (slice 1) (slice 2) t (t * w) (t * (w * w)))
    refine ⟨fun e => if e < 2 ^ n then c e else d (e - 2 ^ n), fun x => ?_⟩
    suffices ∀ (y : Fin n → Fin 3) (a : Fin 3), f (snoc y a) =
        synth w (n + 1) (fun e => if e < 2 ^ n then c e else d (e - 2 ^ n)) (snoc y a) by
      rw [← snoc_eta x]
      exact this _ _
    intro y a
    rw [synth_snoc hw]
    have low : synth w n (fun e => if e < 2 ^ n then c e else d (e - 2 ^ n)) y = synth w n c y :=
      lsum_congr fun e he => by simp only [ite_eq_left (List.mem_range.mp he)]
    have high : synth w n (fun e => if 2 ^ n + e < 2 ^ n then c (2 ^ n + e)
        else d (2 ^ n + e - 2 ^ n)) y = synth w n d y :=
      lsum_congr fun e _ => by
        simp only [ite_eq_right (show ¬ 2 ^ n + e < 2 ^ n by omega), Nat.add_sub_cancel_left]
    rw [low, high, ← hc, ← hd]
    have b := hf (Fin.last n) (snoc y 0)
    rw [put_last, put_last, put_last] at b
    have s := hw.sum
    have cu := hw.cube
    match a with
    | 0 => simp [rot]; grind
    | 1 => simp [rot]; grind
    | 2 => simp [rot]; grind

omit hw in
theorem phase_put (e : Nat) (x : Fin n → Fin 3) (v : Fin n) (a : Fin 3) :
    phase n e (put x v a) = phase n e (put x v 0) + signed (e.testBit v) a := by
  have split : phase n e (put x v a) = phase n e (put x v 0) +
      lsum (List.finRange n) fun u => if u = v then signed (e.testBit v) a else 0 := by
    rw [phase, phase, ← lsum_add]
    refine lsum_congr fun u _ => ?_
    by_cases h : u = v
    · subst h
      simp only [put, ite_true]
      cases e.testBit u <;> simp only [signed, ite_true, Bool.false_eq_true, ite_false] <;> grind
    · simp only [put, ite_eq_right h]
      grind
  rw [split, lsum_single (List.nodup_finRange n) (List.mem_finRange v)
    fun u _ h => ite_eq_right h, ite_eq_left rfl]

theorem synth_bianchi (n : Nat) (c : Nat → F) : Bianchi (synth w n c) := fun v x => by
  rw [synth, synth, synth, ← lsum_add, ← lsum_add]
  refine lsum_eq_zero fun e _ => ?_
  rw [phase_put e x v 0, phase_put e x v 1, phase_put e x v 2, rot_add hw, rot_add hw, rot_add hw]
  have := rot_sum hw (e.testBit v)
  grind

end

end Canon.QuarticCheck
