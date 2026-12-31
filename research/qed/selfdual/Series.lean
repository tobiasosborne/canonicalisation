import Std

/-! Formal weak-field arithmetic over ℚ. No analytic special functions are postulated.
    j indexes positive powers starting with the first, i.e. n = j+1.
    For output rows we skip the Maxwell term, so row j has n = j+2. -/
set_option autoImplicit false
namespace SelfDual

abbrev Series := Nat → Rat

def total : Nat → Series → Rat
  | 0, _ => 0
  | k+1, f => total k f + f k

theorem total_congr {f g : Series} {k : Nat} (h : ∀ i, i < k → f i = g i) :
    total k f = total k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total, total, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem total_head (k : Nat) (f : Series) :
    total (k+1) f = f 0 + total k (fun i => f (i+1)) := by
  induction k with
  | zero => simp [total, Rat.zero_add, Rat.add_zero]
  | succ k ih => rw [total, ih, total, Rat.add_assoc]

/-- Ordinary Cauchy product, including both endpoints. -/
def mulAt (x y : Series) (n : Nat) : Rat := total (n+1) fun i => x i * y (n-i)

def quadratic (x : Series) (j : Nat) : Rat := total j fun i => x i * x (j-1-i)

theorem quadratic_local {x y : Series} {j : Nat} (h : ∀ i, i < j → x i = y i) :
    quadratic x j = quadratic y j := by
  apply total_congr
  intro i hi
  rw [h i hi, h (j-1-i) (by omega)]

def unitSeries (x : Series) : Series
  | 0 => 1
  | i+1 => x i

theorem square_split (x : Series) (j : Nat) :
    mulAt (unitSeries x) (unitSeries x) (j+1) = 2*x j + quadratic x j := by
  rw [mulAt, total, total_head]
  simp only [unitSeries, Nat.sub_zero, Nat.sub_self, Rat.one_mul, Rat.mul_one]
  have h : total j (fun i => x i * unitSeries x (j+1-(i+1))) = quadratic x j := by
    apply total_congr
    intro i hi
    rw [show j+1-(i+1) = (j-1-i)+1 by omega, unitSeries]
  change (x j + total j (fun i => x i * unitSeries x (j+1-(i+1)))) + x j = _
  rw [h]
  grind

/-- Riccati equation y C' = C − C² + y², C=y coth y in powers of (2y)². -/
def Riccati (x : Series) : Prop :=
  ∀ j : Nat, (2*j+2 : Rat)*x j = x j - mulAt (unitSeries x) (unitSeries x) (j+1)
                                   + (if j = 0 then 1/4 else 0)

def next (x : Series) (j : Nat) : Rat :=
  ((if j = 0 then 1/4 else 0) - quadratic x j) / (2*j+3 : Rat)

theorem riccati_iff (x : Series) : Riccati x ↔ ∀ j, x j = next x j := by
  unfold Riccati next
  apply forall_congr'
  intro j
  rw [square_split]
  have nz : (2*j+3 : Rat) ≠ 0 := by grind
  have inv := Rat.inv_mul_cancel _ nz
  rw [Rat.div_def]
  constructor <;> intro h <;> grind

def lookup (xs : List Rat) (j : Nat) : Rat := xs[j]?.getD 0

def table : Nat → List Rat
  | 0 => []
  | k+1 => let xs := table k; xs ++ [next (lookup xs) k]

@[simp] theorem table_length (k : Nat) : (table k).length = k := by
  induction k <;> simp_all [table]

theorem table_extend {j k : Nat} (h : j < k) :
    lookup (table (k+1)) j = lookup (table k) j := by
  rw [table, lookup, lookup, List.getElem?_append_left (by simpa using h)]

theorem table_new (k : Nat) :
    lookup (table (k+1)) k = next (lookup (table k)) k := by
  rw [table, lookup, List.getElem?_append_right (by simp)]
  simp

def solution (j : Nat) : Rat := lookup (table (j+1)) j

theorem prefix_correct {j k : Nat} (h : j < k) : lookup (table k) j = solution j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hj : j = k
    · subst k; rfl
    · exact (table_extend (by omega)).trans (ih (by omega))

theorem solution_riccati : Riccati solution := by
  apply (riccati_iff _).mpr
  intro j
  calc
    solution j = next (lookup (table j)) j := table_new j
    _ = next solution j := by
      unfold next
      rw [quadratic_local (x := lookup (table j)) (y := solution)
        (fun _ hi => prefix_correct hi)]

theorem riccati_unique {x : Series} (hx : Riccati x) : x = solution := by
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    rw [(riccati_iff _).mp hx, (riccati_iff _).mp solution_riccati, next, next,
      quadratic_local ih]

/-- Extend positive inverse odd powers of κ to a full series in w=1/κ. -/
def oddSeries (q : Series) (k : Nat) : Rat := if k%2 = 1 then q (k/2) else 0

theorem odd_at (q : Series) (i : Nat) : oddSeries q (2*i+1) = q i := by
  simp [oddSeries, show (2*i+1)/2 = i by omega]

theorem even_at (q : Series) (i : Nat) : oddSeries q (2*i) = 0 := by
  simp [oddSeries]

theorem total_odd (k : Nat) (f : Series) (hz : ∀ i, f (2*i) = 0) :
    total (2*k+1) f = total k (fun i => f (2*i+1)) := by
  induction k with
  | zero => simp [total, show f 0 = 0 from hz 0, Rat.zero_add]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1+1)+1 by omega, total, total, ih,
        show 2*k+1+1 = 2*(k+1) by omega, hz, Rat.add_zero, total]

theorem odd_square (q : Series) (j : Nat) :
    mulAt (oddSeries q) (oddSeries q) (2*(j+1)) = quadratic q (j+1) := by
  unfold mulAt
  rw [total_odd _ _ (by intro i; rw [even_at, Rat.zero_mul])]
  apply total_congr
  intro i hi
  rw [odd_at, show 2*(j+1)-(2*i+1) = 2*(j+1-1-i)+1 by omega, odd_at]

/-- d/dκ = −w² d/dw, including vanishing constant and linear coefficients. -/
def dKappa (s : Series) (k : Nat) : Rat := -((k-1 : Nat) : Rat) * s (k-1)

/-- Proper-time integration, ∫ exp(-t) t^p dt = p!, assumed coefficientwise. -/
def fact : Nat → Rat
  | 0 => 1
  | k+1 => (k+1 : Rat) * fact k

def moments (x : Series) (i : Nat) : Rat := fact (2*i+1) * x i

def properTime (x : Series) (j : Nat) : Rat :=
  -fact (2*j+1) * mulAt (unitSeries x) (unitSeries x) (j+2) / 8

def differential (q : Series) (j : Nat) : Rat :=
  let xi := oddSeries q;
  -(3*mulAt xi xi (2*(j+1)) - dKappa xi (2*(j+1))) / 32

def row (x : Series) (j : Nat) : Rat × Rat :=
  let q := moments x
  (q (j+1) / (8*(2*j+2 : Rat)), -((2*j+1 : Rat)*q j + 3*quadratic q (j+1))/32)

theorem properTime_extract {x : Series} (hx : Riccati x) (j : Nat) :
    properTime x j = (row x j).1 := by
  have eq := hx (j+1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Rat.natCast_add] at eq
  have fm : fact (2*(j+1)+1) =
      (2*j+3 : Rat) * ((2*j+2 : Rat) * fact (2*j+1)) := by
    rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega, fact, fact]
    grind
  simp only [properTime, row, moments, fm]
  have inv := Rat.inv_mul_cancel _ (show (8*(2*j+2 : Rat)) ≠ 0 by grind)
  simp only [Rat.div_def]
  grind

theorem differential_extract (x : Series) (j : Nat) :
    differential (moments x) j = (row x j).2 := by
  simp only [differential, row, odd_square, dKappa,
    show 2*(j+1)-1 = 2*j+1 by omega, odd_at]
  grind

/-- A table long enough for this row computes both analytic coefficient rules. -/
theorem row_correct {x : Series} (hx : Riccati x) {j k : Nat} (h : j+1 < k) :
    row (lookup (table k)) j = (properTime x j, differential (moments x) j) := by
  rw [properTime_extract hx, differential_extract, Prod.eta, riccati_unique hx]
  have hm : ∀ i, i < k → moments (lookup (table k)) i = moments solution i := by
    intro i hi
    simp only [moments, prefix_correct hi]
  simp only [row, hm _ h, hm j (by omega),
    quadratic_local (j := j+1) (x := moments (lookup (table k))) (y := moments solution)
      (fun i hi => hm i (by omega))]

/-- S=(y/sinh y)^2, U=y coth(y) S. The derivative gives U_n=(1−n) S_n.
    norm includes the factorial. The two sides are bare and mass logarithms. -/
theorem cutoff_log_cancels (n norm S U : Rat) (h : U = (1-n)*S) :
    norm * (U + 2*(2*n-2)*S) = (3/2)*(2-2*n)*(-norm*S) := by grind

theorem mass_scheme_shift (n one bare log d : Rat) :
    (bare - (3/2)*(2-2*n)*one*(log + 5/6 + d)) -
    (bare - (3/2)*(2-2*n)*one*(log + 5/6)) = 3*(n-1)*one*d := by grind

theorem projected_four_photon :
    ((1 : Rat)-7/4)/1440 = -1/1920 ∧
    ((40 : Rat)/9 - 7/4*(1315/252))/1440 = -5/1536 := by grind

end SelfDual

def main : IO Unit := do
  let xs := SelfDual.table 50
  IO.println "n,A_n,B_n"
  for j in [:49] do
    let (a,b) := SelfDual.row (SelfDual.lookup xs) j
    IO.println s!"{j+2},{a},{b}"
