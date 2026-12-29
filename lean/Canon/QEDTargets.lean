import Std

/-!
# Scalar integer checks for the two reference processes

No modular arithmetic, finite-field interpolation or graph traversal.
The combinatorial derivation of the three triangular equations is in
docs/proofs/qed.md. Here we verify them by exact addition and multiplication,
prove uniqueness to any specified precision, and evaluate both examples.
-/
namespace Canon.QEDTargets

abbrev Series := Nat → Nat
abbrev Matrix := Nat → Nat → Nat

def below (m : Nat) (f : Series) := ((List.range m).map f).sum

def conv (a b : Series) (n : Nat) : Nat := below (n+1) fun k => a k * b (n-k)

def Fits (precision : Nat) (raw offset : Series) (weight : Matrix) (values : Series) : Prop :=
  ∀ n < precision, raw n =
    values n + offset n + below n (fun k => values k * weight n k)

def check (precision : Nat) (raw offset : Series) (weight : Matrix) (values : Series) : Bool :=
  (List.range precision).all fun n => raw n ==
    values n + offset n + below n (fun k => values k * weight n k)

theorem check_iff {d : Nat} {b c a : Series} {m : Matrix} :
    check d b c m a = true ↔ Fits d b c m a := by
  simp [check, Fits, List.all_eq_true]

theorem unique {d : Nat} {b c x y : Series} {m : Matrix}
    (hx : Fits d b c m x) (hy : Fits d b c m y) (n : Nat) (hn : n < d) :
    x n = y n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have same : below n (fun k => x k * m n k) = below n (fun k => y k * m n k) := by
      unfold below
      apply congrArg List.sum
      refine List.map_inj_left.mpr fun k hk => ?_
      rw [ih k (List.mem_range.mp hk) (by have := List.mem_range.mp hk; omega)]
    have eq := (hx n hn).symm.trans (hy n hn)
    rw [same] at eq
    exact Nat.add_right_cancel (Nat.add_right_cancel eq)

/-- Vacuum mass at 2n vertices, before taking connected parts. -/
def vac : Series
  | 0 => 1
  | n+1 => (2*n+1) * vac n

def one (n : Nat) := (2*n+1) * vac n
def two (n : Nat) := (2*n+2) * one n
def residual (n k : Nat) := vac (n-k)
def zero : Series := fun _ => 0

def table (xs : List Nat) : Series := fun k => xs[k]?.getD 0

/-- Including the free electron at order zero. -/
def electron := table [1, 2, 10, 74, 706, 8162, 110410]

theorem electron_fits : Fits 7 one zero residual electron :=
  check_iff.mp (by decide +kernel)

/-- Two disconnected lines can be paired to the sinks in either order. -/
def separate (n : Nat) := 2 * conv electron one n

/-- C(z)/(1-z C(z))^m. Multiplying by (1-z C(z)) removes one gap.
The fuel bounds the number of degree decreases and gap decreases. -/
def dress : Nat → Nat → Series
  | 0, _, _ => 0
  | _+1, 0, n => electron n
  | _+1, _+1, 0 => electron 0
  | t+1, m+1, n+1 => dress t m (n+1) + conv electron (dress t (m+1)) n

def internal (n k : Nat) : Nat :=
  if k = 0 then 0 else dress (n+k+1) (2*k-1) (n-k)

def pendant : Series
  | 0 => 1
  | n+1 => conv electron electron n

def proper := table [0, 1, 3, 20, 189]
def scattering := table [0, 2, 26, 330, 4546, 69154, 1162266]

theorem proper_fits : Fits 5 electron pendant internal proper :=
  check_iff.mp (by decide +kernel)

theorem scattering_fits : Fits 7 two separate residual scattering :=
  check_iff.mp (by decide +kernel)

/-- At four loops, insert two named photons into successive internal gaps.
For two open lines the five-loop order has six internal photons. -/
theorem targets {p b : Series} (hp : Fits 5 electron pendant internal p)
    (hb : Fits 7 two separate residual b) :
    p 4 * 7 * 8 = 10584 ∧ b 6 = 1162266 := by
  rw [unique hp proper_fits 4 (by decide), unique hb scattering_fits 6 (by decide)]
  decide +kernel

end Canon.QEDTargets
