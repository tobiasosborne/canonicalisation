import Std
/-! Algebra for the crossed massive banana projection.
    Analytic input and algorithm-to-Python correspondence are separate. -/
set_option autoImplicit false
namespace Banana

def gram (a b c h u v : Rat) : Rat :=
  let w := a+h-b-c
  let x := b-a-u
  let y := c-a-v
  4*(a-1)*u*v - (a-1)*w^2 - v*x^2 - u*y^2 + w*x*y

theorem mass_cut (u v : Rat) :
    gram 0 0 0 0 u v = -u*v*(4+u+v) := by
  unfold gram
  grind

/-- Total degree of a time monomial, and degree cap on each product
    of j copies of P-P₀. The last Dirichlet gamma is always singular. -/
theorem degree (m D j i l a c e : Int)
    (order : 0 < D) (hom : e+a+c = 3*m+D) (cap : e+i+l ≤ 3*j) :
    let r := m-j
    let x := a-i-r
    let y := c-l-r
    D ≤ x+y-r ∧ 1-(x+y-r) ≤ 0 := by omega

theorem shifted_master (e a b c : Rat)
    (first : 3*a = -4) (second : (1-3*e)*b = -4*(1-e)*a)
    (third : (2-3*e)*c = -4*(2-e)*b) :
    3*(1-3*e)*(2-3*e)*(16*a+8*b+c) = 128*e*(1-2*e) := by
  have hb := congrArg (fun x => (2-3*e)*x) second
  have hc := congrArg (fun x => (1-3*e)*x) third
  have ha := congrArg (fun x => e*(1-2*e)*x) first
  grind

theorem chart (x y r a b c h : Rat) :
    (1-x-y+x*y+r)*a + (x-x*y-r)*b + (y-x*y-r)*c + (x*y+r)*h =
      a + (b-a)*x + (c-a)*y + (a+h-b-c)*(x*y+r) := by grind

/-- Quadratic form for the Gaussian coefficient extractor. -/
theorem complete (u v w x y : Rat) :
    (2*u*x+w*y)^2*v + (2*v*y+w*x)^2*u - w*(2*u*x+w*y)*(2*v*y+w*x) =
      (4*u*v-w^2)*(u*x^2+v*y^2+w*x*y) := by grind

/-- The three local differential rules for the radial moments.
    h = j-m-3/2; X = (m+2) M_{m+1,a,c}(j); U,V also raise a or c;
    P = (j-1/2) M_{m,a,c}(j-1). The premises are the four
    cancellations of consecutive half-rising factorials. -/
theorem radial (h a c I X U V P : Rat) (nz : h ≠ 0)
    (hx : h*X = -(h+1+a)*(h+1+c)*I)
    (hu : h*U = (a+1)*(h+1+c)*I)
    (hv : h*V = (c+1)*(h+1+a)*I)
    (hp : h*P = (h+1+a)*(h+1+c)*I) :
    X = -P ∧ -(X+U) = (h+1+c)*I ∧ -(X+V) = (h+1+a)*I := by
  have eq : ∀ s t : Rat, h*s = h*t → s = t := by
    intro s t e
    have e' : h*(s-t) = 0 := by grind
    have := (Rat.mul_eq_zero.mp e').resolve_left nz
    grind
  refine ⟨eq _ _ ?_,eq _ _ ?_,eq _ _ ?_⟩ <;> grind

/-- Substitution of an infinitesimal Laurent vector field v(z)=z^r
    through integration by parts. The slots are the tested monomial's
    degree, vector field degree and unchanged radial moment. -/
theorem radial_ibp (l r M : Rat) :
    l*M + r*M - (l+r)*M = 0 := by grind

theorem centre (T X Y : Rat) :
    (1-T^2*X^2)*(1-T^2*Y^2) - T^2*(1-X^2)*(1-Y^2) =
    (1-T^2)*(1-T^2*X^2*Y^2) := by grind

theorem uniformise (q delta coshw z : Rat)
    (ch : 2*q*coshw = 2-delta+delta*z) :
    2*(1-(q*coshw)) = delta*(1-z) ∧
    delta-2*(1-q*coshw) = delta*z := by grind

/-- z=t², u=eta. Clears the squared sinh factor in the Jacobian. -/
theorem jacobian (u z : Rat) :
    (1+u^2+2*u*z)^2 - (1-u^2)^2 =
       4*u*(z+u)*(1+u*z) := by grind

theorem chebyshev (u z : Rat) :
    2*(1+u^2+2*u*z)^2-(1-u^2)^2 =
       1+u^4+6*u^2+8*u*z+8*u^3*z+8*u^2*z^2 := by grind

theorem lagrange_step (u : Rat) (nz : u ≠ -1) :
    (1+u)^2*(1-2*u/(1+u)) = 1-u^2 := by
  have n : 1+u ≠ 0 := by grind
  have e : (1+u)*(2*u/(1+u)) = 2*u := by
    rw [Rat.mul_comm, Rat.div_mul_cancel n]
  grind

/-- Projected rows carry b^(k+1) T^s times a power series in T².
    These bounds include the worst shifted dimension, rank two. -/
theorem precision (k a c i j n : Int) (hk : k ≤ 2) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hi : 0 ≤ i) (hj : n+2 < j) :
    let s := a+c-3*k-1+i;
    -7 ≤ s ∧ -4 ≤ k+1+s ∧ 2*n < k+1+s+2*j := by omega

/-- Finite convolution at coefficient n. The triangular grouping and
    truncation statements below hold for arbitrary signed rational rows. -/
abbrev Seq := Nat → Rat

def sum (f : Seq) : Nat → Rat
  | 0 => 0
  | n+1 => sum f n + f n

theorem sum_congr {f g : Seq} (m : Nat) (eq : ∀ i, i < m → f i = g i) :
    sum f m = sum g m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sum, sum, ih (fun i h => eq i (by omega)), eq k (by omega)]

def mul (f g : Seq) (n : Nat) : Rat :=
  sum (fun i => f i*g (n-i)) (n+1)

theorem truncate (f g f' g' : Seq) (N n : Nat) (hn : n ≤ N)
    (hf : ∀ i ≤ N, f i = f' i) (hg : ∀ i ≤ N, g i = g' i) :
    mul f g n = mul f' g' n := by
  exact sum_congr _ (fun i hi => by rw [hf i (by omega), hg (n-i) (by omega)])

theorem clear (f g : Seq) (a b : Rat) (n : Nat) :
    mul (fun i => a*f i) (fun i => b*g i) n = (a*b)*mul f g n := by
  unfold mul
  generalize n+1 = m
  induction m with
  | zero => simp [sum]
  | succ k ih =>
    simp only [sum, ih]
    grind

def separate (P : Seq) (X Y : Nat → Seq) (n : Nat) : Rat :=
  sum (fun j => P j*mul (X j) (Y j) (n-j)) (n+1)

theorem separated_exact (P P' : Seq) (X Y X' Y' : Nat → Seq) (N n : Nat)
    (hn : n ≤ N) (hp : ∀ i ≤ N, P i = P' i)
    (hx : ∀ j i, i+j ≤ N → X j i = X' j i)
    (hy : ∀ j i, i+j ≤ N → Y j i = Y' j i) :
    separate P X Y n = separate P' X' Y' n := by
  apply sum_congr
  intro j hj
  rw [hp j (by omega), truncate (X j) (Y j) (X' j) (Y' j) (N-j) (n-j)
    (by omega) (fun i h => hx j i (by omega)) (fun i h => hy j i (by omega))]

end Banana
