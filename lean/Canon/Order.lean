import Std

/-!
# Exact arithmetic for group and orbit orders

The digits in a list run from least to most significant. The arithmetic
operates on naturals. Separate bounds on each step justify the widths
used for the corresponding arithmetic expressions in `src/order.rs`.
-/

namespace Canon.Order

def radix : Nat := 1000000000

private theorem radix_pos : 0 < radix := by decide

abbrev Limbs := List Nat

def value : Limbs → Nat
  | [] => 0
  | x :: xs => x + radix * value xs

/-- Long division can temporarily leave zeros at the most significant end. -/
def Bounded (xs : Limbs) : Prop := ∀ x ∈ xs, x < radix

/-- Every digit fits the radix. Only the last digit must be positive. -/
def Valid : Limbs → Prop
  | [] => True
  | x :: xs => x < radix ∧ Valid xs ∧ (xs = [] → 0 < x)

structure Represents (xs : Limbs) (n : Nat) : Prop where
  valid : Valid xs
  value_eq : value xs = n

variable {xs ys q : Limbs} {x y c f d r n : Nat}

theorem zero_spec : Represents [] 0 := ⟨trivial, rfl⟩

theorem one_spec : Represents [1] 1 := ⟨⟨by decide, trivial, by decide⟩, rfl⟩

theorem Valid.bounded (hx : Valid xs) : Bounded xs := by
  induction xs with
  | nil => simp [Bounded]
  | cons x xs ih =>
    rw [Bounded, List.forall_mem_cons]
    exact ⟨hx.1, ih hx.2.1⟩

theorem Valid.value_eq_zero (hx : Valid xs) : value xs = 0 ↔ xs = [] := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    rw [Valid] at hx
    simp [value, radix, Nat.mul_eq_zero, ih hx.2.1]
    exact fun h ht => Nat.ne_of_gt (hx.2.2 ht) h

private theorem split_value (hx : x < radix) (xs : Limbs) :
    value (x :: xs) / radix = value xs ∧ value (x :: xs) % radix = x :=
  (Nat.div_mod_unique radix_pos).mpr ⟨rfl, hx⟩

/-- Structural equality agrees with equality of represented counts. -/
theorem eq_of_value_eq (hx : Valid xs) (hy : Valid ys) (h : value xs = value ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact ((hy.value_eq_zero).mp h.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (hx.value_eq_zero).mp h
    | cons y ys =>
      have a := split_value hx.1 xs
      have b := split_value hy.1 ys
      rw [h] at a
      rw [a.2.symm.trans b.2, ih hx.2.1 hy.2.1 (a.1.symm.trans b.1)]

private theorem cons_spec (hx : x < radix) (ht : Valid xs) (hp : 0 < n)
    (he : x + radix * value xs = n) : Represents (x :: xs) n := by
  refine ⟨⟨hx, ht, ?_⟩, he⟩
  rintro rfl
  simpa [← he, value] using hp

/-! ## Bounds for individual operations -/

theorem limb_fits (hx : x < radix) : x < 2 ^ 32 := Nat.lt_trans hx (by decide)

theorem add_step (hx : x < radix) (hy : y < radix) (hc : c < 2) :
    x + y + c < 2 ^ 32 ∧ (x + y + c) / radix < 2 := by
  rw [Nat.div_lt_iff_lt_mul radix_pos]
  unfold radix at *
  omega

private theorem block_lt {a b k : Nat} (ha : a < b) (hx : x < k) :
    a * k + x < b * k := by
  have h := Nat.mul_le_mul_right k ha
  rw [Nat.succ_mul] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) h

theorem mul_step (hx : x < radix) (hc : c < f) :
    x * f + c < radix * f ∧ (x * f + c) / radix < f := by
  rw [Nat.div_lt_iff_lt_mul radix_pos, Nat.mul_comm f radix]
  exact ⟨block_lt hx hc, block_lt hx hc⟩

theorem div_step (hx : x < radix) (hr : r < d) :
    r * radix + x < d * radix ∧ (r * radix + x) / d < radix ∧
      (r * radix + x) % d < d := by
  have hd := Nat.zero_lt_of_lt hr
  rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm radix d]
  exact ⟨block_lt hr hx, block_lt hr hx, Nat.mod_lt _ hd⟩

theorem mul_fits (hx : x < radix) (hc : c < f) (hf : f < 2 ^ 64) :
    x * f + c < 2 ^ 128 := by
  exact Nat.lt_trans (mul_step hx hc).1
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hf radix_pos) (by decide))

theorem div_fits (hx : x < radix) (hr : r < d) (hd : d < 2 ^ 64) :
    r * radix + x < 2 ^ 128 := by
  exact Nat.lt_trans (div_step hx hr).1
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hd radix_pos) (by decide))

/-! ## Addition -/

/-- The low digit is written now, and the carry goes into the remaining work. -/
private theorem carry_cons {s k : Nat} (ht : Represents xs (k + s / radix))
    (hp : 0 < n) (he : s + radix * k = n) : Represents (s % radix :: xs) n := by
  apply cons_spec (Nat.mod_lt _ radix_pos) ht.valid hp
  rw [ht.value_eq, Nat.add_comm k, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, he]

/-- Missing digits on either side are zero up to the longer length. -/
def addCarry (xs ys : Limbs) (c : Nat) : Limbs :=
  if xs = [] ∧ ys = [] then
    if c = 0 then [] else [c]
  else
    let s := xs.headD 0 + ys.headD 0 + c
    s % radix :: addCarry xs.tail ys.tail (s / radix)
termination_by xs.length + ys.length
decreasing_by
  simp only [List.length_tail, ← List.length_eq_zero_iff] at *
  omega

private theorem Valid.head_lt (hx : Valid xs) : xs.headD 0 < radix := by
  cases xs with
  | nil => exact radix_pos
  | cons _ _ => exact hx.1

private theorem Valid.tail (hx : Valid xs) : Valid xs.tail := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact hx.2.1

private theorem value_uncons (xs : Limbs) :
    value xs = xs.headD 0 + radix * value xs.tail := by cases xs <;> rfl

theorem addCarry_spec (hx : Valid xs) (hy : Valid ys) (hc : c < 2) :
    Represents (addCarry xs ys c) (value xs + value ys + c) := by
  induction xs, ys, c using addCarry.induct with
  | case1 xs ys h =>
    rw [addCarry, ite_eq_left h, ite_eq_left rfl]
    obtain ⟨rfl, rfl⟩ := h
    exact zero_spec
  | case2 xs ys c h hn =>
    rw [addCarry, ite_eq_left h, ite_eq_right hn]
    obtain ⟨rfl, rfl⟩ := h
    have hc1 : c = 1 := by omega
    subst c
    exact one_spec
  | case3 xs ys c h s ih =>
    have hp : 0 < value xs + value ys + c := by
      apply Nat.pos_of_ne_zero
      intro he
      simp only [Nat.add_eq_zero_iff, hx.value_eq_zero, hy.value_eq_zero] at he
      exact h he.1
    have hc' := (add_step hx.head_lt hy.head_lt hc).2
    rw [addCarry, ite_eq_right h]
    apply carry_cons (ih hx.tail hy.tail hc') hp
    rw [value_uncons xs, value_uncons ys, Nat.mul_add]
    dsimp only [s]
    ac_rfl

def add (xs ys : Limbs) : Limbs := addCarry xs ys 0

theorem add_spec (hx : Valid xs) (hy : Valid ys) :
    Represents (add xs ys) (value xs + value ys) :=
  addCarry_spec hx hy (by decide : 0 < 2)


/-! ## Multiplication -/

/-- Drain the final carry, which may span several limbs. -/
def digits (n : Nat) : Limbs :=
  if n = 0 then [] else n % radix :: digits (n / radix)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem digits_spec (n : Nat) : Represents (digits n) n := by
  induction n using digits.induct with
  | case1 => rw [digits, ite_eq_left rfl]; exact zero_spec
  | case2 n hn ih =>
    rw [digits, ite_eq_right hn]
    apply cons_spec (Nat.mod_lt _ radix_pos) ih.valid (Nat.pos_of_ne_zero hn)
    rw [ih.value_eq, Nat.mod_add_div]

def mulCarry (f : Nat) : Limbs → Nat → Limbs
  | [], c => digits c
  | x :: xs, c =>
    let t := x * f + c
    t % radix :: mulCarry f xs (t / radix)

theorem mulCarry_spec (hx : Valid xs) (hc : c < f) :
    Represents (mulCarry f xs c) (value xs * f + c) := by
  induction xs generalizing c with
  | nil => simpa [mulCarry, value] using digits_spec c
  | cons x xs ih =>
    have hp : 0 < value (x :: xs) := Nat.pos_of_ne_zero (fun he =>
      List.cons_ne_nil x xs (hx.value_eq_zero.mp he))
    have ht := ih hx.2.1 (mul_step hx.1 hc).2
    rw [mulCarry]
    apply carry_cons ht (Nat.add_pos_left (Nat.mul_pos hp (Nat.zero_lt_of_lt hc)) _)
    rw [value, Nat.add_mul, Nat.mul_assoc]
    ac_rfl

def mulWord (xs : Limbs) (f : Nat) : Limbs :=
  if f = 0 then [] else if f = 1 then xs else mulCarry f xs 0

theorem mulWord_spec (hx : Valid xs) (f : Nat) :
    Represents (mulWord xs f) (value xs * f) := by
  unfold mulWord
  split
  · subst f
    rw [Nat.mul_zero]
    exact zero_spec
  · rename_i hf
    split
    · subst f
      exact ⟨hx, (Nat.mul_one _).symm⟩
    · exact mulCarry_spec hx (Nat.pos_of_ne_zero hf)

def product (factors : List Nat) : Limbs := factors.foldl mulWord [1]

private theorem fold_spec (hx : Valid xs) (factors : List Nat) :
    Represents (factors.foldl mulWord xs) (value xs * factors.prod) := by
  induction factors generalizing xs with
  | nil => exact ⟨hx, (Nat.mul_one _).symm⟩
  | cons f fs ih =>
    have h := mulWord_spec hx f
    rw [List.foldl_cons, List.prod_cons, ← Nat.mul_assoc, ← h.value_eq]
    exact ih h.valid

theorem product_spec (factors : List Nat) :
    Represents (product factors) factors.prod := by
  simpa only [product, one_spec.value_eq, Nat.one_mul] using fold_spec one_spec.valid factors


end Canon.Order
