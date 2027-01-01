import Std

/-! Formal recurrence and singularity obstruction. The analytic input in
    twoLoop_obstruction concerns the individual scaled limits and existence
    of a finite ordinary-point bound for P-recursive sequences. -/
set_option autoImplicit false
namespace Borel

abbrev Seq := Nat → Rat

def sum (f : Seq) : Nat → Rat
  | 0 => 0
  | k+1 => sum f k + f k

theorem sum_congr {f g : Seq} (m : Nat) (eq : ∀ i, i < m → f i = g i) :
    sum f m = sum g m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sum, sum, ih (fun i h => eq i (by omega)), eq k (by omega)]

def Riccati (h : Seq) : Prop :=
  h 0 = 1 ∧ ∀ n : Nat, (2*(n:Rat)+3)*h (n+1) =
  (if n = 0 then 1 else 0) - sum (fun i => h (i+1)*h (n-i)) n

theorem riccati_unique (h k : Seq) (hh : Riccati h) (hk : Riccati k) : h = k := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact hh.1.trans hk.1.symm
    | n+1 =>
      have e : sum (fun i => h (i+1)*h (n-i)) n = sum (fun i => k (i+1)*k (n-i)) n :=
        sum_congr n (fun i hi => by rw [ih (i+1) (by omega), ih (n-i) (by omega)])
      have he := hh.2 n
      rw [e, ← hk.2 n] at he
      have zero : (2*(n:Rat)+3)*(h (n+1)-k (n+1)) = 0 := by grind
      have hn : (0 : Rat) ≤ (n:Rat) := Rat.natCast_nonneg
      have hnz : 2*(n:Rat)+3 ≠ 0 := by grind
      have := (Rat.mul_eq_zero.mp zero).resolve_left hnz
      grind

/-- Coefficients in ascending degree. A nontrivial recurrence has a
    coefficient nonzero arbitrarily far along the sequence. -/
def poly (p : List Rat) (n : Nat) : Rat :=
  p.foldr (fun a z => a + (n:Rat)*z) 0

def PRecursive (y : Seq) : Prop :=
  ∃ (ps : List (List Rat)) (start : Nat),
    (∀ m : Nat, ∃ n ≥ m, ∃ i < ps.length, poly ps[i]! n ≠ 0) ∧
    ∀ n ≥ start, sum (fun i => poly ps[i]! n * y (n+i)) ps.length = 0

/-- Each interior pinch has the same scaled value in units of πi. -/
theorem pinch_count (localTerm : Seq) (n : Nat)
    (each : ∀ r, r < n → localTerm r = 4) :
    sum localTerm n = 4*(n:Rat) := by
  induction n with
  | zero => simp [sum] <;> grind
  | succ n ih =>
    rw [sum, ih (fun i hi => each i (by omega)), each n (by omega)]
    grind

/-- Finite ordinary point bound and pinched convolution limits are analytic
    hypotheses. Index n means the point 2πi(n+1). -/
theorem twoLoop_obstruction (y : Seq) (regular : Nat → Prop)
    (density endpoints linear : Seq) (interior : Nat → Seq)
    (ordinary : PRecursive y → ∃ bound, ∀ n ≥ bound, regular n)
    (bounded : ∀ n, regular n → density n = 0)
    (decomp : ∀ n, density n = 3*(sum (interior n) n + endpoints n) + linear n)
    (pinch : ∀ n r, r < n → interior n r = 4)
    (lowerOrder : ∀ n, endpoints n = 0 ∧ linear n = 0) : ¬ PRecursive y := by
  intro recurs
  obtain ⟨k,h⟩ := ordinary recurs
  have eq := bounded (k+1) (h (k+1) (by omega))
  rw [decomp, pinch_count _ _ (pinch _), (lowerOrder _).1, (lowerOrder _).2] at eq
  have hn : (0 : Rat) ≤ (k:Rat) := Rat.natCast_nonneg
  grind

end Borel
