import Canon.Quartic.Basis
import Canon.Quartic.Reduction

/-!
Select ordinary Riemann monomials by verifying a two-sided inverse in
the checked rational Fourier coordinates. Gaussian elimination is an
untrusted witness producer. Its pivot choices are immaterial.
-/
namespace Canon.Quartic.Ordinary

abbrev Mat := Nat → Nat → Rat
abbrev Vec := Nat → Rat

def total (f : Vec) : Nat → Rat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_add (a b : Vec) (n : Nat) :
    total (fun i => a i + b i) n = total a n + total b n := by
  induction n with
  | zero => simp [total] <;> grind
  | succ n ih => rw [total, ih, total, total]; grind

theorem total_ext {a b : Vec} {n : Nat} (h : ∀ i < n, a i = b i) :
    total a n = total b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_scale (z : Rat) (a : Vec) (n : Nat) :
    total (fun i => z * a i) n = z * total a n := by
  induction n with
  | zero => simp [total] <;> grind
  | succ n ih => rw [total, ih, total]; grind

theorem exchange (a : Mat) (n m : Nat) :
    total (fun i => total (a i) m) n = total (fun j => total (fun i => a i j) n) m := by
  induction n with
  | zero =>
    simp only [total]
    induction m with
    | zero => rfl
    | succ m ih => rw [total]; grind
  | succ n ih =>
    rw [total, ih, ← total_add]
    rfl

def delta (i j : Nat) : Rat := if i = j then 1 else 0

def applyMatrix (n : Nat) (a : Mat) (x : Vec) : Vec :=
  fun i => total (fun j => a i j * x j) n

def mul (n : Nat) (a b : Mat) : Mat :=
  fun i j => total (fun k => a i k * b k j) n

def IsInverse (n : Nat) (a b : Mat) : Prop :=
  ∀ i < n, ∀ j < n, mul n a b i j = delta i j

def checkInverse (n : Nat) (a b : Mat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j => mul n a b i j == delta i j

theorem checkInverse_iff {n : Nat} {a b : Mat} :
    checkInverse n a b ↔ IsInverse n a b := by
  simp [checkInverse, IsInverse, List.all_eq_true]

theorem diagonal (x : Vec) (i n : Nat) :
    applyMatrix n delta x i = if i < n then x i else 0 := by
  unfold applyMatrix
  induction n with
  | zero => simp [total] <;> grind
  | succ n ih =>
    rw [total, ih]
    by_cases h : i = n
    · simp [delta, h] <;> grind
    · have h' : i < n+1 ↔ i < n := by omega
      simp [delta, h, h'] <;> grind

theorem inverse_apply {n : Nat} {a b : Mat} (h : IsInverse n a b) (x : Vec) (i : Nat)
    (hi : i < n) : applyMatrix n a (applyMatrix n b x) i = x i := by
  suffices applyMatrix n a (applyMatrix n b x) i = applyMatrix n delta x i by
    rwa [diagonal, ite_eq_left hi] at this
  unfold applyMatrix
  simp only [← total_scale]
  rw [exchange (fun k j => a i k * (b k j * x j))]
  apply total_ext
  intro j hj
  rw [← h i hi j hj, mul, Rat.mul_comm _ (x j), ← total_scale]
  apply total_ext
  intro k _
  grind

/-- Two-sided verification gives a unique set of coordinates for every
target, including a zero-dimensional block. -/
theorem ordinary_exact {n : Nat} {a b : Mat} (hab : checkInverse n a b)
    (hba : checkInverse n b a) (x y : Vec) :
    (∀ i < n, applyMatrix n a y i = x i) ↔ (∀ i < n, applyMatrix n b x i = y i) := by
  constructor
  · intro h i hi
    rw [← inverse_apply (checkInverse_iff.mp hba) y i hi]
    apply total_ext
    intro j hj
    rw [h j hj]
  · intro h i hi
    rw [← inverse_apply (checkInverse_iff.mp hab) x i hi]
    apply total_ext
    intro j hj
    rw [h j hj]

/-- Divide a row by its content after clearing one pivot column. Nonzero
pivots and nonzero row content make this operation reversible over Q. -/
theorem clear_iff (p v d a b x y : Rat) (hp : p ≠ 0) (hd : d ≠ 0) (hb : b = y) :
    (p*a-v*b)/d = (p*x-v*y)/d ↔ a = x := by
  grind

abbrev Dense := Array (Array Rat)

def read (a : Dense) : Mat := fun i j => ((a[i]?.getD #[])[j]?).getD 0

def square (n : Nat) (a : Mat) : Dense :=
  Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => a i.val j.val

theorem read_square {n i j : Nat} {a : Mat} (hi : i < n) (hj : j < n) :
    read (square n a) i j = a i j := by
  simp [read, square, hi, hj]

-- Augment by the identity. Even an erroneous output is subjected to both
-- product tests below.
def inverseMatrix (n : Nat) (a : Dense) : Option Dense := Id.run do
  let mut rows := Array.ofFn fun i : Fin n =>
    a[i.val]! ++ Array.ofFn (fun j : Fin n => delta i.val j.val)
  for col in [0:n] do
    let mut pivot := col
    for i in [col:n] do
      if rows[i]![col]! != 0 then
        pivot := i
        break
    let p := rows[pivot]![col]!
    if p == 0 then return none
    let v := rows[pivot]!.map (· / p)
    rows := (rows.set! pivot rows[col]!).set! col v
    for i in [0:n] do
      if i == col then continue
      let q := rows[i]![col]!
      if q == 0 then continue
      let row := rows[i]!.zipWith (fun x y => x - q*y) v
      rows := rows.set! i row
  return some (rows.map (fun row => row.extract n (2*n)))

def nonsingular (n : Nat) (a : Dense) : Bool :=
  match inverseMatrix n a with
  | none => false
  | some b => checkInverse n (read a) (read b) && checkInverse n (read b) (read a)

theorem nonsingular_exact {n : Nat} {a : Dense} (h : nonsingular n a) :
    ∃ b, ∀ x y, (∀ i < n, applyMatrix n (read a) y i = x i) ↔
      (∀ i < n, applyMatrix n b x i = y i) := by
  unfold nonsingular at h
  split at h
  · contradiction
  · rw [Bool.and_eq_true] at h
    obtain ⟨hl,hr⟩ := h
    exact ⟨_, ordinary_exact hl hr⟩

/-- Each e₁ in a binary monomial contributes +1 or -1 to the exponent,
depending on the frequency at that site. -/
def monomial (n mask : Nat) : Canon.Quartic.Sum :=
  (List.range (2^n)).map fun x =>
    let power := ((List.range n).map fun i =>
      if mask.testBit i then (if x.testBit i then 2 else 1) else 0).sum
    (x, unit (false, ⟨power%3, by omega⟩))

def column (t : Table) (n mask : Nat) (ds : List Descriptor) : Array Rat :=
  let terms := monomial n mask
  (ds.map fun d =>
    let z := coefficient t d.root terms
    if d.half then coordinate (t (2^n-1-d.root)).weight z
    else if d.scalar = 1 then z.a else z.b).toArray

/-- Transpose of the coordinate matrix on the chosen monomials. Both
products with the candidate inverse must be the identity. -/
def pivotMatrix (t : Table) (n : Nat) (ds : List Descriptor) (masks : List Nat) : Dense :=
  (masks.map fun mask => column t n mask ds).toArray

def verify (n : Nat) (m : Matrix) (order : Nat) (masks : List Nat) : Bool :=
  if !fourRegular n m then false else
  let gs := transitions (2^n) (((action n m).map compile).map step)
  let tags := discover gs (2^n)
  let t := fun i => tags[i]?.getD default
  let ds := descriptors gs (2^n) t
  masks.length == ds.length && masks.all (· < 2^n) &&
    verifyBasis n m order ds && nonsingular ds.length (pivotMatrix t n ds masks)

theorem verify_exact {n order : Nat} {m : Matrix} {masks : List Nat}
    (h : verify n m order masks) :
    let gs := ((action n m).map compile).map step
    let t := fun i => (discover gs (2^n))[i]?.getD default
    let ds := descriptors gs (2^n) t
    let a := read (pivotMatrix t n ds masks)
    masks.length = ds.length ∧ (∀ x ∈ masks, x < 2^n) ∧ verifyBasis n m order ds ∧
      ∃ b, ∀ x y, (∀ i < ds.length, applyMatrix ds.length a y i = x i) ↔
        (∀ i < ds.length, applyMatrix ds.length b x i = y i) := by
  unfold verify at h
  split at h
  · contradiction
  · simp only [transitions_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, nonsingular_exact h.2⟩

end Canon.Quartic.Ordinary
