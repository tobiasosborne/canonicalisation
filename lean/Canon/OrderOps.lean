import Canon.Order

/-!
Digit algorithms shared between group orders, orbital counts and character
averages. Lists are little-endian. Internal calculations may have excess
zeros at the high end. Public answers are normalised.
-/

namespace Canon.Order

variable {xs ys zs : Limbs} {x y z f c d r : Nat}

private theorem pos : 0 < radix := by decide

private theorem split (xs : Limbs) :
    value xs = xs.headD 0 + radix * value xs.tail := by
  cases xs <;> simp [value]

private theorem cons_bound :
    Bounded (x :: xs) ↔ x < radix ∧ Bounded xs := by
  simp only [Bounded, List.forall_mem_cons]

theorem Bounded.head (h : Bounded xs) : xs.headD 0 < radix := by
  cases xs with
  | nil => exact pos
  | cons _ _ => exact (cons_bound.mp h).1

theorem Bounded.tail (h : Bounded xs) : Bounded xs.tail := by
  cases xs with
  | nil => exact h
  | cons _ _ => exact (cons_bound.mp h).2

def trim : Limbs → Limbs
  | [] => []
  | x :: xs =>
    let t := trim xs
    if t = [] ∧ x = 0 then [] else x :: t

theorem trim_spec (h : Bounded xs) : Represents (trim xs) (value xs) := by
  induction xs with
  | nil => exact zero_spec
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := cons_bound.mp h
    obtain ⟨valid,eq⟩ := ih ht
    rw [trim, value, ← eq]
    dsimp only
    split
    · rename_i e
      rw [e.1, e.2]
      exact zero_spec
    · rename_i e
      exact ⟨⟨hx,valid,fun t => Nat.pos_of_ne_zero (fun ez => e ⟨t,ez⟩)⟩, rfl⟩

/-! ## Fused multiplication by a word and addition of a word -/

/-- The initial carry need not be smaller than the multiplier. -/
theorem fused_fits (hx : x < radix) (hf : f < 2 ^ 64) (hc : c < 2 ^ 64) :
    x * f + c < 2 ^ 128 ∧ (x * f + c) / radix < 2 ^ 64 := by
  have he : x * f + c < radix * 2^64 := by
    have h := Nat.mul_le_mul_right (2^64) hx
    rw [Nat.succ_mul] at h
    have := Nat.mul_le_mul_left x (Nat.le_of_lt hf)
    omega
  rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm (2^64)]
  exact ⟨Nat.lt_trans he (by decide),he⟩

private theorem mul_bounded (h : Bounded xs) (f c : Nat) :
    Bounded (mulCarry f xs c) ∧ value (mulCarry f xs c) = value xs * f + c := by
  induction xs generalizing c with
  | nil =>
    simpa only [mulCarry, value, Nat.zero_mul, Nat.zero_add] using
      And.intro (digits_spec c).valid.bounded (digits_spec c).value_eq
  | cons x xs ih =>
    rw [mulCarry, cons_bound, value, value]
    obtain ⟨bound,e⟩ := ih h.tail ((x * f + c) / radix)
    refine ⟨⟨Nat.mod_lt _ pos, bound⟩, ?_⟩
    rw [e, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have := Nat.mod_add_div (x*f+c) radix
    omega

def mulAdd (xs : Limbs) (f c : Nat) := trim (mulCarry f xs c)

theorem mulAdd_spec (hx : Valid xs) (f c : Nat) :
    Represents (mulAdd xs f c) (value xs * f + c) := by
  obtain ⟨h,e⟩ := mul_bounded hx.bounded f c
  rw [← e]
  exact trim_spec h

/-! ## Long division -/

/-- Process high digits first. The partial remainder is the next carry. -/
def divide (d : Nat) : Limbs → Limbs × Nat
  | [] => ([],0)
  | x :: xs =>
    let (qs,r) := divide d xs
    let u := r * radix + x
    (u / d :: qs, u % d)

private theorem div_invariant (h : Bounded xs) (hd : 0 < d) :
    Bounded (divide d xs).1 ∧ (divide d xs).2 < d ∧
      (divide d xs).2 + d * value (divide d xs).1 = value xs := by
  induction xs with
  | nil => exact ⟨by simp [divide, Bounded], hd, by simp [divide, value]⟩
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := cons_bound.mp h
    obtain ⟨bh,hr,e⟩ := ih ht
    obtain ⟨_,hdiv,hmod⟩ := div_step hx hr
    simp only [divide, value, cons_bound]
    refine ⟨⟨hdiv,bh⟩, hmod, ?_⟩
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, ← e, Nat.mul_add radix,
      Nat.mul_comm _ radix, Nat.mul_left_comm d radix]
    ac_rfl

def divRem (xs : Limbs) (d : Nat) : Limbs × Nat :=
  let (q,r) := divide d xs
  (trim q, r)

theorem divRem_spec (hx : Valid xs) (hd : 0 < d) :
    Represents (divRem xs d).1 (value xs / d) ∧ (divRem xs d).2 = value xs % d := by
  obtain ⟨bound,r,e⟩ := div_invariant hx.bounded hd
  obtain ⟨q,m⟩ := (Nat.div_mod_unique hd).mpr ⟨e,r⟩
  rw [q, m]
  exact ⟨trim_spec bound,rfl⟩

/-! ## Multi-limb product -/

/-- Each destination digit is read before it is overwritten. A u64 is
enough for a product of two limbs plus the old digit and the carry. -/
theorem row_fits (hx : x < radix) (hf : f < radix) (hz : z < radix) (hc : c < radix) :
    x * f + z + c < 2 ^ 64 ∧ (x * f + z + c) / radix < radix := by
  have bound : x * f + z + c < radix * radix := by
    have := Nat.mul_le_mul (show x ≤ radix - 1 by omega) (show f ≤ radix - 1 by omega)
    unfold radix at *
    omega
  rw [Nat.div_lt_iff_lt_mul pos]
  exact ⟨Nat.lt_trans bound (by decide), bound⟩

/-- Add one shifted row to an accumulator. Implicit high zeros are
materialised when the accumulator runs out. -/
def row (f : Nat) : Limbs → Limbs → Nat → Limbs
  | [], _, c => [c]
  | x :: xs, zs, c =>
    let t := x * f + zs.headD 0 + c
    t % radix :: row f xs zs.tail (t / radix)

theorem row_spec (hx : Bounded xs) (hz : Bounded zs) (len : zs.length ≤ xs.length)
    (hf : f < radix) (hc : c < radix) :
    Bounded (row f xs zs c) ∧ (row f xs zs c).length = xs.length + 1 ∧
      value (row f xs zs c) = value xs * f + value zs + c := by
  induction xs generalizing zs c with
  | nil =>
    have e : zs = [] := List.eq_nil_of_length_eq_zero (by simp_all)
    simp [row, value, e, Bounded, hc]
  | cons x xs ih =>
    obtain ⟨_,hb⟩ := row_fits (cons_bound.mp hx).1 hf hz.head hc
    obtain ⟨h,lt,e⟩ := ih hx.tail hz.tail
      (by simp only [List.length_tail, List.length_cons] at *; omega) hb
    simp only [row, value, cons_bound, List.length_cons]
    refine ⟨⟨Nat.mod_lt _ pos,h⟩, congrArg Nat.succ lt, ?_⟩
    rw [e, split zs, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    have := Nat.mod_add_div (x*f + zs.headD 0 + c) radix
    omega

/-- After a row, the first digit is final. Pass the rest of the
accumulator to the next row. -/
def accumulate (xs : Limbs) : Limbs → Limbs → Limbs
  | [], zs => zs
  | f :: fs, zs =>
    let digits := row f xs zs 0
    digits.headD 0 :: accumulate xs fs digits.tail

theorem accumulate_spec (hx : Bounded xs) (hy : Bounded ys)
    (hz : Bounded zs) (len : zs.length ≤ xs.length) :
    Bounded (accumulate xs ys zs) ∧
    value (accumulate xs ys zs) = value xs * value ys + value zs := by
  induction ys generalizing zs with
  | nil => simp [accumulate, value, hz]
  | cons f fs ih =>
    obtain ⟨h,l,e⟩ := row_spec hx hz len (cons_bound.mp hy).1 pos
    obtain ⟨b,t⟩ := ih hy.tail h.tail (by rw [List.length_tail,l]; omega)
    simp only [accumulate, cons_bound, value]
    refine ⟨⟨h.head,b⟩, ?_⟩
    rw [t, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (value xs) radix]
    rw [split (row f xs zs 0), Nat.add_zero] at e
    omega

def multiply (xs ys : Limbs) := trim (accumulate xs ys [])

theorem multiply_spec (hx : Valid xs) (hy : Valid ys) :
    Represents (multiply xs ys) (value xs * value ys) := by
  obtain ⟨h,e⟩ := accumulate_spec hx.bounded hy.bounded
    (show Bounded [] by simp [Bounded]) (Nat.zero_le _)
  rw [value, Nat.add_zero] at e
  rw [← e]
  exact trim_spec h

/-! ## Magnitude order and subtraction -/

private theorem shorter (hx : Valid xs) (hy : Valid ys)
    (len : xs.length < ys.length) : value xs < value ys := by
  induction xs generalizing ys with
  | nil =>
    have ne : ys ≠ [] := fun h => by simp [h] at len
    exact Nat.pos_of_ne_zero (fun e => ne (hy.value_eq_zero.mp e))
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have t := ih hx.2.1 hy.2.1 (by simpa using len)
      have := hx.1
      rw [value, value]
      unfold radix at *
      omega

private theorem snoc_lt {xs ys : Limbs} (len : xs.length = ys.length) (x y : Nat) :
    xs ++ [x] < ys ++ [y] ↔ xs < ys ∨ (xs = ys ∧ x < y) := by
  induction xs generalizing ys with
  | nil =>
    have e : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    simp [e, List.cons_lt_cons_iff]
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [List.cons_append, List.cons_lt_cons_iff, List.cons.injEq, ih (by simpa using len :
        xs.length = ys.length)]
      grind

private theorem same_width (hx : Valid xs) (hy : Valid ys)
    (len : xs.length = ys.length) : xs.reverse < ys.reverse ↔ value xs < value ys := by
  induction xs generalizing ys with
  | nil =>
    have e : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    simp [e]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have l : xs.length = ys.length := by simpa using len
      rw [List.reverse_cons, List.reverse_cons, snoc_lt (by simp [l]),
        ih hx.2.1 hy.2.1 l, List.reverse_inj, value, value]
      have hx' := hx.1
      have hy' := hy.1
      have eq : xs = ys ↔ value xs = value ys :=
        ⟨congrArg value, eq_of_value_eq hx.2.1 hy.2.1⟩
      rw [eq]
      unfold radix at *
      omega

def less (xs ys : Limbs) : Prop :=
  xs.length < ys.length ∨ (xs.length = ys.length ∧ xs.reverse < ys.reverse)

instance (xs ys : Limbs) : Decidable (less xs ys) := by unfold less; infer_instance

theorem less_iff (hx : Valid xs) (hy : Valid ys) :
    less xs ys ↔ value xs < value ys := by
  by_cases eq : xs.length = ys.length
  · simp [less, eq, same_width hx hy eq]
  · rcases Nat.lt_or_gt_of_ne eq with l | l
    · exact iff_of_true (.inl l) (shorter hx hy l)
    · unfold less
      have := shorter hy hx l
      omega

def borrow (x y c : Nat) : Nat := if x < y + c then 1 else 0

def subtract : Limbs → Limbs → Nat → Limbs
  | [], _, _ => []
  | x :: xs, ys, c =>
    let b := borrow x (ys.headD 0) c
    (x + b*radix - (ys.headD 0 + c)) :: subtract xs ys.tail b

theorem borrow_spec (hx : x < radix) (hy : y < radix) (hc : c < 2) :
    let b := borrow x y c
    b < 2 ∧ y+c ≤ x + b*radix ∧ x + b*radix < 2^32 ∧ x + b*radix - (y+c) < radix := by
  unfold borrow radix at *
  split <;> simp only [Nat.one_mul, Nat.zero_mul] <;> omega

private theorem subtract_spec (hx : Bounded xs) (hy : Bounded ys)
    (hc : c < 2) (le : value ys + c ≤ value xs) :
    Bounded (subtract xs ys c) ∧ value (subtract xs ys c) + value ys + c = value xs := by
  induction xs generalizing ys c with
  | nil =>
    simp only [value] at le
    exact ⟨by simp [subtract, Bounded], by simp only [subtract, value]; omega⟩
  | cons x xs ih =>
    obtain ⟨hb,hl,_,h⟩ := borrow_spec (cons_bound.mp hx).1 hy.head hc
    rw [value, split ys] at le
    have himp : value ys.tail + borrow x (ys.headD 0) c ≤ value xs := by
      have := (cons_bound.mp hx).1
      unfold borrow
      unfold radix at *
      split <;> omega
    obtain ⟨hr,he⟩ := ih hx.tail hy.tail hb himp
    simp only [subtract, value, cons_bound]
    refine ⟨⟨h,hr⟩, ?_⟩
    rw [split ys]
    unfold radix at *
    omega

def checkedSub (xs ys : Limbs) : Option Limbs :=
  if less xs ys then none else some (trim (subtract xs ys 0))

theorem checkedSub_spec (hx : Valid xs) (hy : Valid ys) :
    match checkedSub xs ys with
    | none => value xs < value ys
    | some zs => value ys ≤ value xs ∧ Represents zs (value xs - value ys) := by
  by_cases h : less xs ys
  · rw [checkedSub, ite_eq_left h]
    exact (less_iff hx hy).mp h
  · rw [checkedSub, ite_eq_right h]
    have le := Nat.le_of_not_gt (mt (less_iff hx hy).mpr h)
    obtain ⟨b,e⟩ := subtract_spec hx.bounded hy.bounded (show 0 < 2 by decide) le
    refine ⟨le, ?_⟩
    rw [show value xs - value ys = value (subtract xs ys 0) by omega]
    exact trim_spec b

/-! ## Conversion back to bounded integers -/

def narrow (limit : Nat) : Limbs → Option Nat
  | [] => some 0
  | x :: xs => do
    let h ← narrow limit xs
    if h * radix ≤ limit ∧ h * radix + x ≤ limit then some (h * radix + x)
    else none

theorem narrow_spec (xs : Limbs) (limit : Nat) :
    narrow limit xs = if value xs ≤ limit then some (value xs) else none := by
  induction xs with
  | nil => simp [narrow, value]
  | cons x xs ih =>
    rw [narrow,ih,value]
    by_cases h : value xs ≤ limit
    · simp only [ite_eq_left h, Nat.mul_comm (value xs) radix,
        Nat.add_comm _ x, bind, Option.bind]
      split <;> split <;> first | rfl | unfold radix at *; omega
    · have h' : ¬ x + radix * value xs ≤ limit := by unfold radix; omega
      simp [h, h']

/-- With a positive multiplier the fused loop already has no high zero
digits. A zero multiplier can discard the old input before writing c. -/
theorem fused_loop_spec (hx : Valid xs) (hf : 0 < f) (c : Nat) :
    Represents (mulCarry f xs c) (value xs * f + c) := by
  induction xs generalizing c with
  | nil => simpa [value, mulCarry] using digits_spec c
  | cons x xs ih =>
    obtain ⟨bound,e⟩ := mul_bounded hx.bounded f c
    refine ⟨?_,e⟩
    have hpos : 0 < value (x :: xs) :=
      Nat.pos_of_ne_zero (fun e => List.cons_ne_nil x xs (hx.value_eq_zero.mp e))
    rw [mulCarry] at e bound ⊢
    refine ⟨(cons_bound.mp bound).1, (ih hx.2.1 _).valid, ?_⟩
    intro ht
    dsimp only at e ht ⊢
    rw [ht, value, value, Nat.mul_zero, Nat.add_zero] at e
    rw [e]
    exact Nat.add_pos_left (Nat.mul_pos hpos hf) _

/-- An exact division may proceed precisely when the divisor divides the
represented count. -/
theorem exact_division (hx : Valid xs) (hd : 0 < d) :
    (divRem xs d).2 = 0 ↔ d ∣ value xs := by
  rw [(divRem_spec hx hd).2, Nat.dvd_iff_mod_eq_zero]

end Canon.Order
