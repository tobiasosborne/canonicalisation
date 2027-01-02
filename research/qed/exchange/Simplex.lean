import Std

/-! Algebra of the projected, integer-scaled crossing recurrence. The two
    Euler derivatives, gamma recurrence and integral interpretations are
    inputs. Formal differentiation and analytic integration are outside
    these proofs. -/
set_option autoImplicit false
namespace Projective

/-- After scale integration every charge allocation has the same index. -/
theorem radial_index (n j p q k s : Int) (degree : s = 2*(n-j)+p+q) :
    s + 2*j - k - p - q = 2*n - k := by omega

/-- On the simplex EF = S - σ₀ and b∂F = S - F. The common multiplier
    U means -M F^(-M-1). The unknown F drops out entirely. -/
theorem mass_flow (F S σ M G U EG bG : Rat)
    (power : U*F = -M*G)
    (spatial : EG = U*(S-σ))
    (field : bG = U*(S-F)) :
    S*EG = (S-σ)*(bG-M*G) := by
  subst EG
  subst bG
  have p := congrArg (fun z => z*(S-σ)) power
  grind

/-- Clearing all four spin factors leaves a product of only three. -/
def cleared (a b c d X Y Z W : Rat) :=
  a*Y*Z*W + b*X*Z*W + c*X*Y*W + d*X*Y*Z

theorem clear_mass (a b c d X Y Z W A B C D : Rat)
    (hx : X*A=1) (hy : Y*B=1) (hz : Z*C=1) (hw : W*D=1) :
    X*Y*Z*W * (a*A+b*B+c*C+d*D) = cleared a b c d X Y Z W := by
  have ha := congrArg (fun z => z*(a*Y*Z*W)) hx
  have hb := congrArg (fun z => z*(b*X*Z*W)) hy
  have hc := congrArg (fun z => z*(c*X*Y*W)) hz
  have hd := congrArg (fun z => z*(d*X*Y*Z)) hw
  unfold cleared
  grind

theorem mass_pivot (b c d : Rat) :
    cleared (1-b-c-d) b c d 1 1 1 1 = 1 ∧
    cleared (1-b-c-d) b c d 1 1 1 1 - 1 = 0 := by
  unfold cleared
  grind

/-- Rows with a known vertex and a nonzero monomial degree elsewhere.
    The previous rows may be polynomials, represented here as functions. -/
structure Rule (I : Type) where
  vertex : Nat → Rat
  degree : I → Rat
  rhs : Nat → I → (Nat → I → Rat) → Rat
  causal : ∀ n i f g, (∀ m, m < n → ∀ j, f m j = g m j) → rhs n i f = rhs n i g

variable {I : Type}

def Rule.build (r : Rule I) : Nat → Nat → I → Rat
  | 0, _, _ => 0
  | fuel+1, n, i =>
    if r.degree i = 0 then r.vertex n else r.rhs n i (r.build fuel) / r.degree i

def Rule.Solves (r : Rule I) (f : Nat → I → Rat) :=
  ∀ n i, (r.degree i = 0 → f n i = r.vertex n) ∧
    (r.degree i ≠ 0 → f n i * r.degree i = r.rhs n i f)

/-- Any solution of the Euler equations is computed at sufficient depth.
    In particular a missing high-degree row cannot affect an earlier one. -/
theorem mass_exact (r : Rule I) (f : Nat → I → Rat) (h : r.Solves f)
    (fuel n : Nat) (i : I) (enough : n < fuel) :
    r.build fuel n i = f n i := by
  induction fuel generalizing n i with
  | zero => omega
  | succ k ih =>
    rw [Rule.build]
    by_cases hz : r.degree i = 0
    · rw [ite_eq_left hz, (h n i).1 hz]
    · rw [ite_eq_right hz, r.causal n i _ f (fun m hm j => ih m j (by omega))]
      rw [← (h n i).2 hz, Rat.mul_div_cancel hz]

theorem mass_unique (r : Rule I) (f g : Nat → I → Rat)
    (hf : r.Solves f) (hg : r.Solves g) : f=g := by
  funext n i
  exact (mass_exact r f hf (n+1) n i (by omega)).symm.trans
    (mass_exact r g hg (n+1) n i (by omega))

/-- The order bound when multiplying monomial denominator factors.
    Here p = prime−1 and x,y are the two valuations. -/
theorem scale_product (p x y i j : Nat) (a : p*x ≤ 2*i) (b : p*y ≤ 2*j) :
    p*(x+y) ≤ 2*(i+j) := by
  rw [Nat.mul_add]
  omega

theorem factor_cost (p v : Nat) :
    p*v + 1 ≤ (p+1)^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    have a := Nat.mul_le_mul_right (p+1) ih
    rw [Nat.mul_add, Nat.mul_one] at a
    have b := Nat.mul_le_mul_right p (Nat.le_add_left 1 (p*v))
    omega

/-- The Euler quotient respects the change of homogeneity on one derivative.
    An extra A multiplies the radial weight by N, the next by N+1.
    J(A f)=A J(f)−ψ f. -/
theorem radial_transfer (N lin ψ : Rat) :
    N*lin + N*(N+1)*ψ - N*ψ = N*(lin+N*ψ) := by grind

/-- All eight output neighbours, including their first regulator correction.
    The input term is b^i c^j d^l, d here the fourth simplex coordinate. -/
theorem projected_adjoint (i j l k r e b c d : Rat) :
    let a := 1-b-c-d
    let N := i+j+l+r
    (k-e)*(a-b+c-d)+i*b-j*c+l*d+(N+3*e)*(a*a-b*b+c*c-d*d) =
    (N+k+2*e) + (i-2*k-2*N-4*e)*b + (-j-2*N-6*e)*c +
    (l-2*k-2*N-4*e)*d + (2*N+6*e)*(c*c+b*c+b*d+c*d) := by
  dsimp
  grind

theorem two_steps (e x y u v : Rat) :
    (x+u*e)*(y+v*e)=x*y+(u*y+x*v)*e+u*v*e*e := by grind

/-- The endpoint polynomial used for one descending contact update. -/
theorem projected_contact (b c d : Rat) :
    (1-b-c-d)*(b*c+b*d+c*d)+b*c*d =
    b*c+b*d+c*d - (b*b*c+b*b*d+b*c*c+b*d*d+c*c*d+c*d*d+2*b*c*d) := by grind

/-- Integer Horner transport in one linear component. -/
theorem scaled_step (F D bulk prev next P B : Rat)
    (scale : next = D*prev) (step : D*P=bulk+F*D) (source : B=F*next) :
    next*P=prev*bulk+B := by
  subst next B
  have h := congrArg (fun z => prev*z) step
  grind

theorem scaled_boundary (C current addend D prev next P : Rat)
    (scale : next = D*prev) (step : D*P=D*C*current+addend) :
    next*P=D*C*(prev*current)+prev*addend := by
  subst next
  have h := congrArg (fun z => prev*z) step
  grind

theorem degree_bound (n j i m k : Nat) (order : i+j=n) (rank : k≤2)
    (bound : m ≤ 3*i+2*k) : m+4*j ≤ 4*n+4 := by omega

/-- A pole can depend on a coefficient of a transferred polynomial
    only outside this strictly convergent set. -/
def regular (i j l p q : Nat) : Prop :=
  p ≤ i ∧ q ≤ l ∧ q ≤ i+j ∧ p ≤ j+l ∧
  p+q ≤ min (i+j) (min (i+l) (j+l))

theorem regular_up (i j l p q a b c : Nat) (h : regular i j l p q) :
    regular (i+a) (j+b) (l+c) p q := by
  unfold regular at *
  omega

theorem all_faces (i j l p q : Nat) (h : regular i j l p q) :
    p < 1+i ∧ q < 1+l ∧ q < 1+i+j ∧ p < 1+j+l ∧
    p+q < 1+i+j ∧ p+q < 1+i+l ∧ p+q < 1+j+l ∧ p+q < 1+i+j+l := by
  unfold regular at h
  omega

/-- Restoring a gamma ratio with a zero pivot uses multiplication. -/
theorem inverse_shift (r e a b c d : Rat) :
    (r+3*e)*(a+e*b+e*e*c+e*e*e*d) =
    r*a + e*(r*b+3*a) + e*e*(r*c+3*b) + e*e*e*(r*d+3*c) + 3*e*e*e*e*d := by
  grind

/-- Only three emitted coefficients before the last inverse-gamma factor.
    If the scalar Laurent row starts at −3, restoring that factor can use
    its third Taylor coefficient. -/
theorem stream_finite (m3 m2 m1 m0 x y z a b c d : Rat) :
    (m0*x+m1*y+m2*z)*a + (m1*x+m2*y+m3*z)*b + (m2*x+m3*y)*c + m3*x*d =
    m0*(x*a)+m1*(x*b+y*a)+m2*(x*c+y*b+z*a)+m3*(x*d+y*c+z*b) := by grind

/-- In the low scalar layers Γ(1+3ε)/Γ(z+3ε) has a simple zero.
    Adding its order removes both possible exceptional master powers. -/
theorem admissible_periods (s k p q H M z g v : Int)
    (dimension : H = k+2) (layer : M = s+(k+1-p)+(k+1-q))
    (argument : z = s-k-p-q)
    (gamma : -3 - (if M ≤ 3*H-4 then 1 else 0) ≤ g)
    (banana : -(if M ≤ 3*H-4 then 1 else 0) ≤ v) :
    (M ≤ 3*H-4 ↔ z ≤ 0) ∧
    -3 ≤ g+(if z ≤ 0 then 1 else 0) ∧ 0 ≤ v+(if z ≤ 0 then 1 else 0) := by
  have h : M ≤ 3*H-4 ↔ z ≤ 0 := by omega
  simp only [h] at gamma banana
  exact ⟨h,by omega,by omega⟩

/-- Clear 64 from the leading two coefficients of the single insertion
    p₁ z₂ + p₁ (p₁-1) z₁²/2.  Here p₁ = p - 2ε. -/
theorem insertion (p : Rat) :
    18*p + 18*p*(p-1) = 18*p*p ∧
    45*p - 36 + 48*p*(p-1) - 36*(2*p-1) = 48*p*p - 75*p := by grind

/-- Clear 4 from the other insertion p₂ z₁ C₂. Here p₂ = p - 4ε. -/
theorem double_insertion (p v w : Rat) :
    p*(-3*w-4*v) + (-4)*(-3*v) = -3*p*w + 4*(3-p)*v := by grind

/-- The extra four-edge test is strictly positive even at k = p = q = 2,
    where the two complementary marks force the missing degree. -/
theorem four_face (k p q i : Nat) (hk : k ≤ 2) (hp : p ≤ k) (hq : q ≤ k)
    (support : p = 2 → q = 2 → 0 < i) : p+q < 2+k+i := by omega

/-- A common cutoff at both endpoints has a zero finite part for 1/(x(1-x)).
    This is the partial fraction identity after clearing both factors. -/
theorem contact_split (x : Rat) : (1-x) + x = 1 := by grind

/-- The regular part of the one-sided beta term telescopes through a
    finite geometric sum before integrating. -/
def geometric (x : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => 1 + x * geometric x n

theorem beta_constant (x : Rat) (n : Nat) :
    (1-x)*geometric x n = 1 - x^n := by
  induction n with
  | zero => simp [geometric, Rat.pow_zero] <;> grind
  | succ n ih =>
    rw [geometric, Rat.pow_succ]
    have h := congrArg (fun z => x*z) ih
    grind

/-- In the m=2 branch a single lcm clears t(t+1), since it clears
    each of t,t+1. The second lcm is available for l+1. -/
theorem consecutive (t L a b : Int) (ha : t*a=L) (hb : (t+1)*b=L) :
    t*(t+1)*(a-b)=L := by
  have h := congrArg (fun z => t*z) hb
  have g := congrArg (fun z => (t+1)*z) ha
  grind

end Projective
