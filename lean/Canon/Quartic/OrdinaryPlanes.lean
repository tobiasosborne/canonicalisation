import Canon.Quartic.Signed

/-!
# Values modulo two for all binary words at once

A function on frequencies with values in `ℤ[ω]` has two integral components.
Store the parity of each component at all `2 ^ n` words in one natural number.
The change from frequencies to pairing words combines two entries per vertex.
On packed parities this is a fixed number of shifts and exclusive ors, for
any length of the words.
-/

namespace Canon.Quartic.Ordinary

open Lean.Grind Canon.QuarticCheck Canon.Quartic.Compact

/-- The parity of an integer. -/
def odd (a : Int) : Bool := a % 2 == 1

theorem odd_add (a b : Int) : odd (a + b) = (odd a ^^ odd b) := by
  simp only [odd]
  have ha := Int.emod_two_eq a
  have hb := Int.emod_two_eq b
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Int.add_emod, ha, hb]

theorem odd_neg (a : Int) : odd (-a) = odd a := by
  have := odd_add a (-a)
  rw [Int.add_right_neg] at this
  cases h : odd a <;> cases h' : odd (-a) <;> simp_all [show odd 0 = false from rfl]

/-- `x` has integral components with the parities `p` and `q`. -/
def Digit (x : Eis) (p q : Bool) : Prop :=
  ∃ a b : Int, x.re = a ∧ x.im = b ∧ odd a = p ∧ odd b = q

namespace Digit

variable {x y : Eis} {p q r s : Bool}

theorem zero : Digit 0 false false := ⟨0, 0, rfl, rfl, rfl, rfl⟩

theorem add : Digit x p q → Digit y r s → Digit (x + y) (p ^^ r) (q ^^ s) := by
  rintro ⟨a, b, h1, h2, rfl, rfl⟩ ⟨c, d, h3, h4, rfl, rfl⟩
  exact ⟨a + c, b + d, by rw [Eis.re_add, h1, h3, Rat.intCast_add],
    by rw [Eis.im_add, h2, h4, Rat.intCast_add], odd_add .., odd_add ..⟩

theorem neg : Digit x p q → Digit (-x) p q := by
  rintro ⟨a, b, h1, h2, rfl, rfl⟩
  exact ⟨-a, -b, by rw [Eis.re_neg, h1, Rat.intCast_neg], by rw [Eis.im_neg, h2, Rat.intCast_neg],
    odd_neg a, odd_neg b⟩

theorem flip (b : Bool) (h : Digit x p q) : Digit (Compact.flip b x) p q := by
  cases b
  · exact h
  · exact h.neg

theorem omega : Digit x p q → Digit (x * Eis.omega) q (p ^^ q) := by
  rintro ⟨a, b, h1, h2, rfl, rfl⟩
  refine ⟨-b, a + -b, ?_, ?_, odd_neg b, by rw [odd_add, odd_neg]⟩
  · rw [Eis.re_mul, h1, h2, Rat.intCast_neg]
    simp only [Eis.omega]
    grind
  · rw [Eis.im_mul, h1, h2, Rat.intCast_add, Rat.intCast_neg]
    simp only [Eis.omega]
    grind

/-- The powers of `ω` act on parities through the field with four elements. -/
theorem rot (h : Digit x p q) : ∀ a : Fin 3, Digit (x * rot Eis.omega a)
    (if a = 0 then p else if a = 1 then q else p ^^ q)
    (if a = 0 then q else if a = 1 then p ^^ q else p) := by
  intro a
  match a with
  | 0 =>
    have e : x * QuarticCheck.rot Eis.omega 0 = x := by
      simp only [QuarticCheck.rot, ite_true]
      grind
    rw [e]
    exact h
  | 1 => exact h.omega
  | 2 =>
    have e : x * QuarticCheck.rot Eis.omega 2 = x * Eis.omega * Eis.omega := by
      change x * (Eis.omega * Eis.omega) = _
      grind
    rw [e]
    have := h.omega.omega
    rw [show (q ^^ (p ^^ q)) = p by cases p <;> cases q <;> rfl] at this
    exact this

end Digit

/-! ## One vertex -/

/-- Marks the words shorter than `m` digits whose digit `k` is zero. -/
def pattern (k : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => let p := pattern k m; if m = k then p else p ||| p <<< 2 ^ m

theorem pattern_testBit (k m z : Nat) :
    (pattern k m).testBit z = (decide (z < 2 ^ m) && !z.testBit k) := by
  induction m generalizing z with
  | zero =>
    cases z with
    | zero => simp [pattern]
    | succ z =>
      rw [pattern, show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow_of_ne (by omega)]
      simp
  | succ m ih =>
    have two : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [pattern]
    dsimp only
    by_cases low : z < 2 ^ m
    · have : z < 2 ^ (m + 1) := by omega
      split
      · rw [ih, decide_eq_true low, decide_eq_true this]
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, decide_eq_true low, decide_eq_true this,
          decide_eq_false (by omega)]
        simp
    · split
      · rename_i e
        subst e
        rw [ih, decide_eq_false low]
        by_cases h : z < 2 ^ (m + 1)
        · have e : z = 2 ^ m + (z - 2 ^ m) := by omega
          rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
          simp only [Bool.not_false, Bool.not_true, Bool.and_false]
        · rw [decide_eq_false h]
      · rename_i ne
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, decide_eq_false low,
          decide_eq_true (show z ≥ 2 ^ m by omega)]
        by_cases h : z < 2 ^ (m + 1)
        · have lt : z - 2 ^ m < 2 ^ m := by omega
          rw [decide_eq_true h, decide_eq_true lt]
          have e : z = 2 ^ m + (z - 2 ^ m) := by omega
          rcases Nat.lt_or_gt_of_ne ne with less | more
          · have big : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) less
            rw [Nat.testBit_lt_two_pow (show z < 2 ^ k by omega),
              Nat.testBit_lt_two_pow (show z - 2 ^ m < 2 ^ k by omega)]
            rfl
          · conv => rhs; rw [e, Nat.testBit_two_pow_add_gt more]
            rfl
        · rw [decide_eq_false h, decide_eq_false (show ¬ z - 2 ^ m < 2 ^ m by omega)]
          simp

/-- Combine the entries that differ in digit `k`. The mark `low` selects the
words with that digit zero. -/
@[inline] def level (low k : Nat) (x : Nat × Nat) : Nat × Nat :=
  let h := 2 ^ k
  let a := x.1 &&& low
  let b := x.2 &&& low
  let c := (x.1 >>> h) &&& low
  let d := (x.2 >>> h) &&& low
  let s := b ^^^ c
  ((a ^^^ c) ||| ((s ^^^ d) <<< h), (b ^^^ d) ||| ((a ^^^ s) <<< h))

private theorem digit_false {k z : Nat} (h : z.testBit k = false) : z / 2 ^ k % 2 = 0 := by
  have := Nat.testBit_eq_decide_div_mod_eq (x := z) (i := k)
  rw [h] at this
  have := _root_.of_decide_eq_false this.symm
  omega

private theorem digit_true {k z : Nat} (h : z.testBit k = true) : z / 2 ^ k % 2 = 1 := by
  have := Nat.testBit_eq_decide_div_mod_eq (x := z) (i := k)
  rw [h] at this
  exact _root_.of_decide_eq_true this.symm

/-- Digit `k` after subtracting or adding its weight. -/
private theorem digit_shift (k z : Nat) :
    (z.testBit k = false → (z + 2 ^ k).testBit k = true ∧
      (2 ^ k ≤ z → (z - 2 ^ k).testBit k = true)) ∧
    (z.testBit k = true → 2 ^ k ≤ z ∧ (z - 2 ^ k).testBit k = false) := by
  have flip (y : Nat) : (y + 2 ^ k).testBit k = !y.testBit k := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]
  have back (le : 2 ^ k ≤ z) : (z - 2 ^ k).testBit k = !z.testBit k := by
    have := flip (z - 2 ^ k)
    rw [Nat.sub_add_cancel le] at this
    rw [this, Bool.not_not]
  refine ⟨fun h => ⟨by rw [flip, h]; rfl, fun le => by rw [back le, h]; rfl⟩, fun h => ?_⟩
  have le := Nat.ge_two_pow_of_testBit h
  exact ⟨le, by rw [back le, h]; rfl⟩

theorem level_zero {n k z : Nat} (x : Nat × Nat) (hz : z < 2 ^ n) (h : z.testBit k = false) :
    (level (pattern k n) k x).1.testBit z = (x.1.testBit z ^^ x.1.testBit (z + 2 ^ k)) ∧
    (level (pattern k n) k x).2.testBit z = (x.2.testBit z ^^ x.2.testBit (z + 2 ^ k)) := by
  have off : (decide (z ≥ 2 ^ k) && (pattern k n).testBit (z - 2 ^ k)) = false := by
    by_cases le : 2 ^ k ≤ z
    · rw [pattern_testBit, ((digit_shift k z).1 h).2 le]
      simp
    · rw [decide_eq_false le]
      rfl
  have on : (pattern k n).testBit z = true := by rw [pattern_testBit, h, decide_eq_true hz]; rfl
  simp only [level, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_shiftRight, on, Nat.add_comm (2 ^ k) z]
  constructor <;>
    (cases hd : decide (z ≥ 2 ^ k) <;> simp_all)

theorem level_one {n k z : Nat} (x : Nat × Nat) (hz : z < 2 ^ n) (h : z.testBit k = true) :
    (level (pattern k n) k x).1.testBit z =
      (x.2.testBit (z - 2 ^ k) ^^ (x.1.testBit z ^^ x.2.testBit z)) ∧
    (level (pattern k n) k x).2.testBit z =
      ((x.1.testBit (z - 2 ^ k) ^^ x.2.testBit (z - 2 ^ k)) ^^ x.1.testBit z) := by
  obtain ⟨le, back⟩ := (digit_shift k z).2 h
  have off : (pattern k n).testBit z = false := by rw [pattern_testBit, h]; simp
  have on : (pattern k n).testBit (z - 2 ^ k) = true := by
    rw [pattern_testBit, back, decide_eq_true (Nat.lt_of_le_of_lt (Nat.sub_le ..) hz)]
    rfl
  simp only [level, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_shiftRight, on, off, decide_eq_true (show z ≥ 2 ^ k from le),
    show 2 ^ k + (z - 2 ^ k) = z by omega]
  constructor <;>
    (generalize x.1.testBit z = p; generalize x.2.testBit z = q
     generalize x.1.testBit (z - 2 ^ k) = r; generalize x.2.testBit (z - 2 ^ k) = s
     cases p <;> cases q <;> cases r <;> cases s <;> simp)

/-! ## All vertices -/

/-- The choices given by the binary digits. One means that slots are read in
the order `acdb`. -/
def point (n s : Nat) : Fin n → Fin 3 := fun v => if s.testBit v then 1 else 0

theorem point_snoc (n s : Nat) :
    point (n + 1) s = snoc (point n s) (if s.testBit n then 1 else 0) :=
  (snoc_eta (point (n + 1) s)).symm

theorem point_shift {k z : Nat} (h : z.testBit k = true) : point k (z - 2 ^ k) = point k z := by
  have le := Nat.ge_two_pow_of_testBit h
  funext v
  have : (2 ^ k + (z - 2 ^ k)).testBit v.val = (z - 2 ^ k).testBit v.val :=
    Nat.testBit_two_pow_add_gt v.isLt _
  rw [show 2 ^ k + (z - 2 ^ k) = z by omega] at this
  rw [point, point, this]

/-- Process the digits below `k`. -/
def sweep (low : Nat → Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, x => x
  | k + 1, x => level (low k) k (sweep low k x)

/-- The pair of numbers stores the parities of `f` below `2 ^ n`. -/
def Stores (n : Nat) (x : Nat × Nat) (f : Nat → Eis) : Prop :=
  ∀ z < 2 ^ n, Digit (f z) (x.1.testBit z) (x.2.testBit z)

/-- The digits below `k` name choices, the remaining ones a frequency. -/
private def mixed (k : Nat) (c : Nat → Eis) (z : Nat) : Eis :=
  synth Eis.omega k (fun e => c (2 ^ k * (z / 2 ^ k) + e)) (point k z)

private theorem omega_root : Root Eis.omega := ⟨Eis.omega_spec, Eis.three_ne_zero⟩

private theorem mixed_step (k : Nat) (c : Nat → Eis) (z : Nat) :
    (z.testBit k = false → mixed (k + 1) c z = mixed k c z + mixed k c (z + 2 ^ k)) ∧
    (z.testBit k = true → mixed (k + 1) c z =
      mixed k c (z - 2 ^ k) * rot Eis.omega 1 + mixed k c z * rot Eis.omega 2) := by
  have pos := Nat.two_pow_pos k
  have two : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
  have half : z / 2 ^ (k + 1) = z / 2 ^ k / 2 := by rw [two, Nat.div_div_eq_div_mul]
  constructor
  · intro h
    have even := digit_false h
    have base : 2 ^ (k + 1) * (z / 2 ^ (k + 1)) = 2 ^ k * (z / 2 ^ k) := by
      rw [half, two, Nat.mul_assoc, show 2 * (z / 2 ^ k / 2) = z / 2 ^ k by omega]
    have next : (z + 2 ^ k) / 2 ^ k = z / 2 ^ k + 1 := Nat.add_div_right z pos
    have same : point k (z + 2 ^ k) = point k z := by
      have := point_shift ((digit_shift k z).1 h).1
      rw [Nat.add_sub_cancel] at this
      exact this.symm
    rw [mixed, point_snoc, synth_snoc omega_root, h, mixed, mixed, next, same, base]
    simp only [Bool.false_eq_true, ite_false, show (-0 : Fin 3) = 0 from rfl, rot, ite_true]
    rw [show (fun e => c (2 ^ k * (z / 2 ^ k + 1) + e)) =
      fun e => c (2 ^ k * (z / 2 ^ k) + (2 ^ k + e)) from
        funext fun e => congrArg c (by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc])]
    grind
  · intro h
    have odd := digit_true h
    have one : 1 ≤ z / 2 ^ k := by
      generalize z / 2 ^ k = q at odd
      omega
    have le := ((digit_shift k z).2 h).1
    have prev : (z - 2 ^ k) / 2 ^ k = z / 2 ^ k - 1 := by
      have := Nat.add_div_right (z - 2 ^ k) pos
      rw [Nat.sub_add_cancel le] at this
      exact Nat.eq_sub_of_add_eq this.symm
    have base : 2 ^ (k + 1) * (z / 2 ^ (k + 1)) = 2 ^ k * (z / 2 ^ k - 1) := by
      rw [half, two, Nat.mul_assoc, show 2 * (z / 2 ^ k / 2) = z / 2 ^ k - 1 by omega]
    rw [mixed, point_snoc, synth_snoc omega_root, h, mixed, mixed, prev, point_shift h, base]
    simp only [ite_true, show (-1 : Fin 3) = 2 from rfl]
    rw [show (fun e => c (2 ^ k * (z / 2 ^ k) + e)) =
      fun e => c (2 ^ k * (z / 2 ^ k - 1) + (2 ^ k + e)) from funext fun e => congrArg c (by
        have : 2 ^ k * (z / 2 ^ k) = 2 ^ k * (z / 2 ^ k - 1) + 2 ^ k := by
          rw [← Nat.mul_succ]
          exact congrArg _ (Nat.sub_add_cancel one).symm
        omega)]

private theorem sweep_mixed {n : Nat} {low : Nat → Nat} (hl : ∀ k < n, low k = pattern k n)
    {x : Nat × Nat} {c : Nat → Eis} (h : Stores n x c) :
    ∀ k ≤ n, Stores n (sweep low k x) (mixed k c) := by
  intro k
  induction k with
  | zero =>
    intro _ z hz
    have e : mixed 0 c z = c z := by
      simp only [mixed, synth, phase, Nat.pow_zero, Nat.div_one, Nat.one_mul, List.range_one,
        lsum_cons, lsum_nil, List.finRange_zero, rot, ite_true, Nat.add_zero]
      grind
    rw [e]
    exact h z hz
  | succ k ih =>
    intro hk z hz
    have inner := ih (Nat.le_of_succ_le hk)
    rw [sweep, hl k hk]
    cases hd : z.testBit k with
    | false =>
      have lt : z + 2 ^ k < 2 ^ n := by
        -- Digit `k` of a word below `2 ^ n` can be set.
        have b : ∀ i, n ≤ i → (z + 2 ^ k).testBit i = false := by
          intro i hi
          have e : z + 2 ^ k = z ||| 2 ^ k := by
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_or]
            rcases Nat.lt_trichotomy j k with h | h | h
            · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, Nat.testBit_two_pow_of_ne (by omega),
                Bool.or_false]
            · subst h
              rw [((digit_shift j z).1 hd).1, Nat.testBit_two_pow_self, Bool.or_true]
            · rw [Nat.testBit_two_pow_of_ne (by omega), Bool.or_false,
                Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
              have split : 2 ^ j = 2 ^ (k + 1) * 2 ^ (j - (k + 1)) := by
                rw [← Nat.pow_add]
                congr 1
                omega
              have := digit_false hd
              have e : (z + 2 ^ k) / 2 ^ (k + 1) = z / 2 ^ (k + 1) := by
                rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
                  Nat.add_div_right z (Nat.two_pow_pos k)]
                omega
              rw [split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e]
          rw [e, Nat.testBit_or, Nat.testBit_two_pow_of_ne (by omega), Bool.or_false]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) hi))
        exact Nat.lt_pow_two_of_testBit _ b
      obtain ⟨e1, e2⟩ := level_zero (sweep low k x) hz hd
      rw [e1, e2, (mixed_step k c z).1 hd]
      exact (inner z hz).add (inner _ lt)
    | true =>
      obtain ⟨e1, e2⟩ := level_one (sweep low k x) hz hd
      rw [e1, e2, (mixed_step k c z).2 hd]
      exact ((inner _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) hz)).rot 1).add ((inner z hz).rot 2)

/-- Marks for all vertices, computed once per row. -/
def patterns (n : Nat) : Vector Nat n := tab fun k : Fin n => pattern k.val n

/-- Parities of all values on binary words, from those of the coefficients. -/
@[inline] def transform (n : Nat) (low : Vector Nat n) (x : Nat × Nat) : Nat × Nat :=
  sweep (fun k => if h : k < n then low ⟨k, h⟩ else 0) n x

theorem transform_stores {n : Nat} {x : Nat × Nat} {c : Nat → Eis} (h : Stores n x c) :
    Stores n (transform n (patterns n) x) fun s => synth Eis.omega n c (point n s) := by
  intro z hz
  have := sweep_mixed (low := fun k => if h : k < n then patterns n ⟨k, h⟩ else 0)
    (fun k hk => by rw [dite_eq_left hk, patterns, tab_apply]) h n (Nat.le_refl n) z hz
  rwa [mixed, Nat.div_eq_of_lt hz, Nat.mul_zero, show (fun e => c (0 + e)) = c from
    funext fun e => congrArg c (Nat.zero_add e)] at this

end Canon.Quartic.Ordinary
