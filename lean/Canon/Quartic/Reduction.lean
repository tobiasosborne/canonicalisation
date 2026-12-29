import Canon.Quartic.Forest

/-!
A finite sum of frequency words. Equality in the quotient means that
every functional respecting the move relations gives the same value.
The checkable reduction uses one probe per surviving orbit.
-/
namespace Canon.Quartic
open K

theorem distribute (x y z : K) : (x+y)*z = x*z + y*z := by coordinates
theorem shuffle (a b c d : K) : (a+b)+(c+d) = (a+c)+(b+d) := by coordinates
@[simp] theorem zero_add (x : K) : 0 + x = x := by coordinates
@[simp] theorem add_zero (x : K) : x + 0 = x := by coordinates
@[simp] theorem zero_mul (x : K) : 0 * x = 0 := by coordinates
@[simp] theorem mul_one (x : K) : x * 1 = x := by coordinates

abbrev Sum := List (Nat × K)

def eval (f : Nat → K) : Sum → K
  | [] => 0
  | (x,c) :: xs => c * f x + eval f xs

def coefficient (t : Table) (r : Nat) : Sum → K
  | [] => 0
  | (x,c) :: xs =>
    (if (t x).root = r then c * unit (t x).weight else 0) + coefficient t r xs

def probe (t : Table) (r : Nat) := extend t (fun s => if s = r then 1 else 0)

theorem probe_value (t : Table) (r : Nat) (xs : Sum) :
    eval (probe t r) xs = coefficient t r xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨x,c⟩ := a
    rw [eval, coefficient, ih]
    by_cases h : (t x).root = r <;> simp [probe, extend, h]

def dot (f a : Nat → K) : Nat → K
  | 0 => 0
  | k+1 => dot f a k + a k * f k

private theorem dot_add (f a b : Nat → K) (n : Nat) :
    dot f (fun i => a i + b i) n = dot f a n + dot f b n := by
  induction n with
  | zero => simp [dot]
  | succ k ih => rw [dot, ih, distribute, shuffle, ← dot, ← dot]

private theorem dot_zero (f : Nat → K) (n : Nat) : dot f (fun _ => 0) n = 0 := by
  induction n <;> simp_all [dot]

private theorem dot_unit (r : Nat) (c : K) (f : Nat → K) (n : Nat) :
    dot f (fun i => if r = i then c else 0) n = if r < n then c * f r else 0 := by
  induction n with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot, ih]
    by_cases h : r = k
    · simp [h]
    · have h' : r < k+1 ↔ r < k := by omega
      simp [h,h']

def Bounded (n : Nat) (xs : Sum) := ∀ p ∈ xs, p.1 < n

variable {n : Nat} {t : Table} {gs : List Move} {xs ys : Sum}

theorem reduction (ok : check gs n t) (hx : Bounded n xs)
    {f : Nat → K} (hf : Respects gs n f) :
    eval f xs = dot f (fun r => coefficient t r xs) n := by
  induction xs with
  | nil => exact (dot_zero f n).symm
  | cons a xs ih =>
    obtain ⟨x,c⟩ := a
    obtain ⟨h, hs⟩ := List.forall_mem_cons.mp hx
    have facts := follow (check_iff.mp ok) hf (show x < n from h)
    rw [eval, ih hs, facts.2.2.2, extend, mul_assoc]
    simp only [coefficient]
    rw [dot_add _ (fun i => if (t x).root = i then c * unit (t x).weight else 0)
      (fun i => coefficient t i xs), dot_unit, ite_eq_left facts.1]

/-- Equality of the computed surviving coefficients is necessary and
sufficient, including sums supported entirely on contradictory orbits. -/
theorem reduction_exact (ok : check gs n t) (hx : Bounded n xs) (hy : Bounded n ys) :
    (∀ f, Respects gs n f → eval f xs = eval f ys) ↔
      ∀ r < n, Free gs n t r → coefficient t r xs = coefficient t r ys := by
  have valid := check_iff.mp ok
  constructor
  · intro h r _ hr
    rw [← probe_value, ← probe_value]
    apply h
    apply freely valid
    intro s dead
    exact ite_eq_right (by intro eq; exact dead (eq ▸ hr))
  · intro h f hf
    rw [reduction ok hx hf, reduction ok hy hf]
    suffices ∀ k ≤ n, dot f (fun i => coefficient t i xs) k =
        dot f (fun i => coefficient t i ys) k from this n (Nat.le_refl _)
    intro k
    induction k with
    | zero => simp [dot]
    | succ k ih =>
      intro hk
      rw [dot, dot, ih (by omega)]
      by_cases good : Free gs n t k
      · rw [h k (by omega) good]
      · simp [killed valid hf good]

/-- Evaluation of the two trace basis directions on a conjugate pair. -/
theorem trace_pair (z v : K) :
    trace (z*v) = z.a * trace v + z.b * trace (w*v) := by
  simp [trace, w]
  grind

/-- The factor 1/2 for a self-conjugate basis vector compensates for
summing the two equal conjugates. -/
theorem trace_self (eta : Phase) (z v : K) (hz : z = unit eta * z.bar)
    (hv : v.bar = unit eta * v) :
    z*v = ⟨coordinate eta z * trace (multiplier eta*v) / 2, 0⟩ := by
  have real : (z*v).bar = z*v := by
    rw [bar_mul, hv, mul_assoc, mul_comm (bar z), ← hz]
  have e := (descent eta z).1.mp hz
  generalize he : coordinate eta z = q at *
  rw [e] at real ⊢
  simp only [K.ext_iff, bar, trace, scale, mul_a, mul_b] at real ⊢
  grind

end Canon.Quartic
