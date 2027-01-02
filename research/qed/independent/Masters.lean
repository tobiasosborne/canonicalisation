import Std

/-! Independence of the three functions and valuations of both cuts.
    The analytic properties at positive integers, Dirichlet and beta
    moment formulas, and dimension changes are hypotheses in README.md. -/
set_option autoImplicit false
namespace Independent.Masters

-- Clear common rational-function denominators before comparing functions.
abbrev Poly := List Int

def eval (n : Nat) : Poly → Int
  | [] => 0
  | a :: p => a + n * eval n p

def size : Poly → Nat
  | [] => 0
  | a :: p => a.natAbs + size p

theorem poly_bound (p : Poly) (n : Nat) (hn : 0 < n) :
    (eval n p).natAbs ≤ size p * n ^ p.length := by
  induction p with
  | nil => simp [eval, size]
  | cons a p ih =>
    rw [eval, size, List.length_cons, Nat.pow_succ, Nat.add_mul]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    apply Nat.add_le_add
    · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos hn) hn)
    · rw [← Nat.mul_assoc, Nat.mul_comm _ n]
      exact Nat.mul_le_mul_left n ih

/-- A tail of zero values forces every coefficient to vanish, including
    for lists with trailing zeroes. Test n larger than the constant term. -/
theorem zero_tail (p : Poly) (N : Nat) (hz : ∀ n ≥ N, eval n p = 0) :
    ∀ a ∈ p, a = 0 := by
  induction p generalizing N with
  | nil => simp
  | cons a p ih =>
    let k := N + a.natAbs + 1
    have eq := hz k (by unfold k; omega)
    rw [eval] at eq
    have ha : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (d := k) ⟨-eval k p, by grind⟩ (by unfold k; omega)
    have tail : ∀ n ≥ N+1, eval n p = 0 := by
      intro n hn
      have h := hz n (by omega)
      rw [eval, ha, Int.zero_add] at h
      exact (Int.mul_eq_zero.mp h).resolve_left (by omega)
    simpa [ha] using ih (N+1) tail

/-- Values of the banana at positive integers are rational simplex
    moments. Growth here is a property of that function alone. -/
structure Samples where
  num : Nat → Nat
  den : Nat → Nat
  positive : ∀ n ≥ 1, 0 < den n
  growth : ∀ a k : Nat, ∃ N : Nat, ∀ n ≥ N, a * n^k * den n < num n

/-- Given the residues of a cleared relation p+qG+vB=0, and its values
    once q vanishes, no coefficient polynomial is nonzero. The analytic
    premises have no assertion about independence of numerical periods. -/
theorem independent (p q v : Poly) (B : Samples) (res : Nat → Rat)
    (poles : ∀ n ≥ 1, res n ≠ 0 ∧ (eval n q : Rat) * res n = 0)
    (values : (∀ n ≥ 1, eval n q = 0) →
      ∀ n ≥ 1, eval n p * B.den n + eval n v * B.num n = 0) :
    (∀ a ∈ p, a = 0) ∧ (∀ a ∈ q, a = 0) ∧ (∀ a ∈ v, a = 0) := by
  have hq : ∀ n ≥ 1, eval n q = 0 := by
    intro n hn
    obtain ⟨hr, hz⟩ := poles n hn
    have h := (Rat.mul_eq_zero.mp hz).resolve_right hr
    simpa using h
  obtain ⟨N, grow⟩ := B.growth (size p) p.length
  have both : ∀ n ≥ N+1, eval n p = 0 ∧ eval n v = 0 := by
    intro n hn
    have eq := values hq n (by omega)
    have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (B.den n)
      (poly_bound p n (by omega))) (grow n (by omega))
    have absEq := congrArg Int.natAbs
      (show eval n p * B.den n = -(eval n v * (B.num n : Int)) by omega)
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
        Int.natAbs_natCast] at absEq
    have hv : eval n v = 0 := by
      apply Classical.byContradiction
      intro hv
      have hpos : 1 ≤ (eval n v).natAbs := by omega
      have big := Nat.mul_le_mul_right (B.num n) hpos
      omega
    rw [hv, Int.zero_mul, Int.add_zero] at eq
    have pos := B.positive n (by omega)
    exact ⟨(Int.mul_eq_zero.mp eq).resolve_right (by omega), hv⟩
  exact ⟨zero_tail p (N+1) (fun n hn => (both n hn).1), zero_tail q 1 hq,
    zero_tail v (N+1) (fun n hn => (both n hn).2)⟩

/-- Pole order of Gamma(j + slope*epsilon) for nonzero slope. -/
def pole (j : Int) : Int := if j ≤ 0 then 1 else 0

theorem beta_order (x y : Int) : pole x + pole y - pole (x+y) ≤ 1 := by
  unfold pole
  grind

/-- a,h are denominator powers on A,H. The other four residue degrees
    have sum s. All binomials include the cancellation of Gamma(1+r-e).
    The final subtraction of 1 divides by the normalising cut of M. -/
theorem mixed_bound (m d₀ j i l a h s : Int) (pos : 0 < d₀)
    (hom : s+(a-1)+(h-1) = 3*m+d₀) (cap : s+i+l ≤ 3*j) :
    let r := m-j
    let t := a+h-i-l
    let x := h-l-1-2*r
    let y := a-i-1-2*r
    3+3*r-t ≤ 1-d₀ ∧
    pole (2+2*r-t) - pole (3+3*r-t) + (pole x + pole y - pole (x+y)) - 1 ≤ 0 := by
  dsimp only
  have hβ := beta_order (h-l-1-2*(m-j)) (a-i-1-2*(m-j))
  have hd : 3+3*(m-j)-(a+h-i-l) ≤ 0 := by omega
  rw [show pole (3+3*(m-j)-(a+h-i-l)) = 1 from ite_eq_left hd]
  have hp (z) : pole z ≤ 1 := by unfold pole; split <;> omega
  have := hp (2+2*(m-j)-(a+h-i-l))
  omega

/-- A residual pole is possible only when both photon endpoints
    contribute. Adding the order-one zero of the shift gives regular V. -/
theorem massive_bound (m d₀ j i l a c s : Int) (pos : 0 < d₀)
    (hom : s+a+c = 3*m+d₀) (cap : s+i+l ≤ 3*j) :
    let r := m-j
    let x := a-i-r
    let y := c-l-r
    let order := pole (-x) + pole (-y) - pole (1-x-y+r)
    order ≤ 1 ∧ (0 < order → 0 ≤ x ∧ 0 ≤ y) := by
  dsimp only [pole]
  grind

/-- A shift of D=d/2 by one in the four-mass cut. Verify the same
    multiplier from the three negative radial moments of the bubble. -/
theorem shift (D a b c : Rat) (h₁ : 3*a = -4)
    (h₂ : (3*D-2)*b = -4*D*a) (h₃ : (3*D-1)*c = -4*(D+1)*b) :
    (3*D-2)*(3*D-1)*(16*a+8*b+c)*3 =
      -128*(D-1)*(2*D-1) := by
  have t := congrArg (fun z => (3*D-2)*z) h₃
  have u := congrArg (fun z => (3*D-1)*z) h₂
  have v := congrArg (fun z => (D+1)*z) h₂
  rw [show a = -4/3 by grind] at h₂ u v ⊢
  grind

/-- Relative beta normalisation after translating the two uncut
    variables on the two-mass boundary. -/
theorem translate (x t B C : Rat) :
    let A := t*x+B
    let H := t*(1-x)+C
    (A+H-B-C)*(A+H-A*H-B-C+B*C) =
      t^2*(1-(1-x)*B-x*C-t*x*(1-x)) := by grind

end Independent.Masters
