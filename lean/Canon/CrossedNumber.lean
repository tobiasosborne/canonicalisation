import Std

/-!
Formal sums of `ζ^phase / √2^depth`, with `ζ^8 = -1` and `√2 = ζ^2 + ζ^14`.
Equality is decided by clearing √2 and comparing eight integer coefficients.
`same_sound` turns a successful comparison into an equation in every
commutative ring that contains such a `ζ` and an inverse of √2.
-/
universe u

namespace Canon.Crossed

/-- The monomial `ζ^phase / √2^depth`. -/
structure Term where
  phase : Nat
  depth : Nat
  deriving DecidableEq, Repr

/-- A finite formal sum. The empty list is zero. -/
abbrev Sum := List Term

/-- The root of unity `ζ^k`. -/
def root (k : Nat) : Sum := [⟨k % 16, 0⟩]

def timesTerm (x : Term) : Sum → Sum
  | [] => []
  | y :: ys => ⟨x.phase + y.phase, x.depth + y.depth⟩ :: timesTerm x ys

def times : Sum → Sum → Sum
  | [], _ => []
  | x :: xs, ys => timesTerm x ys ++ times xs ys

instance : Mul Sum := ⟨times⟩
instance : Add Sum := ⟨List.append⟩
instance : Zero Sum := ⟨[]⟩
instance : One Sum := ⟨[⟨0, 0⟩]⟩

/-- Multiply a sum of powers of ζ by √2 = ζ^2 + ζ^14. -/
def raise : List Nat → List Nat
  | [] => []
  | k :: ks => (k + 2) :: (k + 14) :: raise ks

def raises : Nat → List Nat → List Nat
  | 0, ks => ks
  | n+1, ks => raises n (raise ks)

/-- The powers of ζ in `√2^depth` times a sum. -/
def clear (depth : Nat) : Sum → List Nat
  | [] => []
  | x :: xs => raises (depth - x.depth) [x.phase] ++ clear depth xs

/-- The coefficient of `ζ^j`, for `j < 8`, after using `ζ^8 = -1`. -/
def coefficient (j : Nat) : List Nat → Int
  | [] => 0
  | k :: ks =>
    (if k % 16 = j then 1 else if k % 16 = j + 8 then -1 else 0) + coefficient j ks

def deepest : Sum → Nat
  | [] => 0
  | x :: xs => max x.depth (deepest xs)

/-- Compare all eight integer coefficients. -/
def compare (x y : Sum) : Bool :=
  let depth := max (deepest x) (deepest y)
  let left := clear depth x
  let right := clear depth y
  (List.range 8).all fun j => decide (coefficient j left = coefficient j right)

/-- Compare two sums exactly. Equal monomials need no coefficients. -/
def same (x y : Sum) : Bool :=
  match x, y with
  | [], [] => true
  | [a], [b] => (Nat.beq (a.phase % 16) (b.phase % 16) && Nat.beq a.depth b.depth) || compare x y
  | _, _ => compare x y

/-- A commutative ring with a primitive sixteenth root of unity and 1/√2. -/
structure Root (A : Type u) [Lean.Grind.CommRing A] where
  zeta : A
  invRoot : A
  eight : zeta ^ 8 = -1
  invert : invRoot * (zeta ^ 2 + zeta ^ 14) = 1

section Value
attribute [local instance] Lean.Grind.Ring.intCast
variable {A : Type u} [Lean.Grind.CommRing A]

/-- The number represented by a formal sum. -/
def Root.value (w : Root A) : Sum → A
  | [] => 0
  | x :: xs => w.zeta ^ x.phase * w.invRoot ^ x.depth + w.value xs

def Root.powers (w : Root A) : List Nat → A
  | [] => 0
  | k :: ks => w.zeta ^ k + w.powers ks

variable (w : Root A)

theorem Root.sixteen : w.zeta ^ 16 = 1 := by
  have h := w.eight
  grind

theorem Root.period (k : Nat) : w.zeta ^ (k % 16) = w.zeta ^ k := by
  have h : w.zeta ^ k = w.zeta ^ (16 * (k / 16) + k % 16) := by rw [Nat.div_add_mod]
  have cycles : ∀ n : Nat, w.zeta ^ (16 * n) = 1 := by
    intro n
    induction n with
    | zero => exact Lean.Grind.Semiring.pow_zero _
    | succ n ih =>
      have full := w.sixteen
      rw [Nat.mul_succ, Lean.Grind.Semiring.pow_add, ih, full]
      grind
  rw [h, Lean.Grind.Semiring.pow_add, cycles]
  grind

theorem Root.value_append (x y : Sum) : w.value (x ++ y) = w.value x + w.value y := by
  induction x with
  | nil => simp only [List.nil_append, Root.value]; grind
  | cons a x ih => simp only [List.cons_append, Root.value, ih]; grind

theorem Root.value_add (x y : Sum) : w.value (x + y) = w.value x + w.value y :=
  w.value_append x y

theorem Root.value_zero : w.value 0 = 0 := rfl

theorem Root.value_one : w.value 1 = 1 := by
  change w.zeta ^ 0 * w.invRoot ^ 0 + 0 = 1
  grind

theorem Root.value_timesTerm (x : Term) (y : Sum) :
    w.value (timesTerm x y) =
      w.zeta ^ x.phase * w.invRoot ^ x.depth * w.value y := by
  induction y with
  | nil => simp only [timesTerm, Root.value]; grind
  | cons b y ih =>
    simp only [timesTerm, Root.value, ih, Lean.Grind.Semiring.pow_add]
    grind

theorem Root.value_mul (x y : Sum) : w.value (x * y) = w.value x * w.value y := by
  change w.value (times x y) = _
  induction x with
  | nil => simp only [times, Root.value]; grind
  | cons a x ih =>
    simp only [times, w.value_append, w.value_timesTerm, ih, Root.value]
    grind

theorem Root.powers_append (x y : List Nat) :
    w.powers (x ++ y) = w.powers x + w.powers y := by
  induction x with
  | nil => simp only [List.nil_append, Root.powers]; grind
  | cons a x ih => simp only [List.cons_append, Root.powers, ih]; grind

theorem Root.powers_raise (x : List Nat) :
    w.powers (raise x) = (w.zeta ^ 2 + w.zeta ^ 14) * w.powers x := by
  induction x with
  | nil => simp only [raise, Root.powers]; grind
  | cons a x ih =>
    simp only [raise, Root.powers, ih, Lean.Grind.Semiring.pow_add]
    grind

theorem Root.powers_raises (n : Nat) (x : List Nat) :
    w.powers (raises n x) = (w.zeta ^ 2 + w.zeta ^ 14) ^ n * w.powers x := by
  induction n generalizing x with
  | zero => simp only [raises, Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    rw [raises, ih, w.powers_raise, Lean.Grind.Semiring.pow_succ _ n,
      Lean.Grind.Semiring.mul_assoc]

theorem Root.unit_pow (n : Nat) : w.invRoot ^ n * (w.zeta ^ 2 + w.zeta ^ 14) ^ n = 1 := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    have h := w.invert
    have regroup : ∀ q r p s : A, q * r * (p * s) = (q * p) * (r * s) := by grind
    rw [Lean.Grind.Semiring.pow_succ _ n, Lean.Grind.Semiring.pow_succ _ n, regroup, ih, h]
    grind

/-- Clearing denominators multiplies the value by a unit. -/
theorem Root.value_clear (depth : Nat) (x : Sum) (bound : deepest x ≤ depth) :
    w.value x = w.invRoot ^ depth * w.powers (clear depth x) := by
  induction x with
  | nil => simp only [clear, Root.value, Root.powers]; grind
  | cons a x ih =>
    simp only [deepest] at bound
    have small : a.depth ≤ depth := by omega
    rw [Root.value, ih (by omega), clear, w.powers_append, w.powers_raises]
    have split : w.invRoot ^ depth = w.invRoot ^ a.depth * w.invRoot ^ (depth - a.depth) := by
      rw [← Lean.Grind.Semiring.pow_add]; congr 1; omega
    have unit := w.unit_pow (depth - a.depth)
    simp only [Root.powers, split]
    generalize w.invRoot ^ (depth - a.depth) = q at *
    generalize (w.zeta ^ 2 + w.zeta ^ 14) ^ (depth - a.depth) = p at *
    grind

def Root.combine (w : Root A) (c : Nat → Int) : Nat → A
  | 0 => 0
  | n+1 => w.combine c n + (c n : A) * w.zeta ^ n

theorem Root.combine_congr {c d : Nat → Int} (n : Nat) (h : ∀ j < n, c j = d j) :
    w.combine c n = w.combine d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Root.combine, Root.combine, ih fun j hj => h j (by omega), h n (by omega)]

theorem Root.combine_add (c d : Nat → Int) (n : Nat) :
    w.combine (fun j => c j + d j) n = w.combine c n + w.combine d n := by
  induction n with
  | zero => simp only [Root.combine]; grind
  | succ n ih =>
    simp only [Root.combine, ih, Lean.Grind.Ring.intCast_add]
    grind

/-- A power of ζ is plus or minus one of the eight basis powers. -/
theorem Root.single (k : Nat) :
    w.zeta ^ k = w.combine (fun j =>
      if k % 16 = j then 1 else if k % 16 = j + 8 then -1 else 0) 8 := by
  rw [← w.period k]
  have small : k % 16 < 16 := Nat.mod_lt _ (by decide)
  have eight := w.eight
  generalize k % 16 = r at small
  have zero : ((0 : Int) : A) = 0 := Lean.Grind.Ring.intCast_zero
  have one : ((1 : Int) : A) = 1 := Lean.Grind.Ring.intCast_one
  have minus : ((-1 : Int) : A) = -1 := by rw [Lean.Grind.Ring.intCast_neg, one]
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [Root.combine, zero, one, minus]
    grind

theorem Root.powers_coefficients (x : List Nat) :
    w.powers x = w.combine (fun j => coefficient j x) 8 := by
  induction x with
  | nil =>
    have zero : ((0 : Int) : A) = 0 := Lean.Grind.Ring.intCast_zero
    simp only [Root.powers, coefficient, Root.combine, zero]
    grind
  | cons a x ih =>
    simp only [Root.powers, coefficient]
    rw [w.combine_add, ← ih, ← w.single]

theorem Root.compare_sound {x y : Sum} (h : compare x y = true) : w.value x = w.value y := by
  simp only [compare, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rw [w.value_clear _ x (Nat.le_max_left _ (deepest y)),
    w.value_clear _ y (Nat.le_max_right (deepest x) _),
    w.powers_coefficients, w.powers_coefficients, w.combine_congr 8 h]

/-- An accepted comparison is an equation in the ring. -/
theorem Root.same_sound {x y : Sum} (h : same x y = true) : w.value x = w.value y := by
  unfold same at h
  split at h
  · rfl
  · next a b =>
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      simp only [Root.value]
      rw [← w.period a.phase, h.1, h.2, w.period]
    · exact w.compare_sound h
  · exact w.compare_sound h

end Value

/-- The assumptions have a model with 17 elements, where 3 has order 16. -/
def seventeen : Root (Fin 17) where
  zeta := 3
  invRoot := 14
  eight := by decide
  invert := by decide

end Canon.Crossed
