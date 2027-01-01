import Std
/-! Exact identities for the projective crossed integral.
    The analytic hypotheses, limits and correspondence with the integral
    and its implementation are specified in README.md. -/
set_option autoImplicit false
namespace Bulk

/-- At the lower face, s₂=0, C_b=Sₓ Sᵧ S₁₋ₓ₋ᵧ.
    The cleared difference in the numerator leaves Sₓ² Sᵧ². -/
theorem face (x y u v s w : Rat) (h : u*v-x*y = s*w) :
    x*u*y*v-x*y*w*s = x^2*y^2 := by grind

/-- Powers of T, b and 2 left by the arc measure, both photon
    integrals, the centre Jacobian and the total-time factor. -/
theorem powers (k a c : Int) :
    (a+c-2*k-1)+2-(2+k) = a+c-3*k-1 ∧
    (a+c-2*k)-(a+c-2*k-1)-2+(2+k) = k+1 ∧
    (2*k+1-a-c)-(2+k) = k-1-a-c := by omega

/-- Odd radial component squared. Here z=t², s=sinh² w, j is the square of
    (1+u)/sqrt((1+u z)(1+u/z)). With delta²=4u/(1+u)² the product of the
    roots is delta t (1+u)/(1-u), which has no negative power of t. -/
theorem odd_one (u z s j : Rat) (n : (1+u*z)*(z+u) ≠ 0) (m : (1+u)^2 ≠ 0)
    (hs : (1-u^2)^2*s = 4*u*(z+u)*(1+u*z))
    (hj : (1+u*z)*(z+u)*j = (1+u)^2*z) :
    (1-u)^2*(s*j) = 4*u*z := by
  have e : ((1+u*z)*(z+u))*((1+u)^2*((1-u)^2*(s*j)-4*u*z)) = 0 := by
    have : ((1+u*z)*(z+u))*((1+u)^2*((1-u)^2*(s*j)-4*u*z)) =
        ((1-u^2)^2*s)*((1+u*z)*(z+u)*j)
          - 4*u*z*(1+u)^2*((1+u*z)*(z+u)) := by grind
    rw [this, hs, hj]
    grind
  have a := (Rat.mul_eq_zero.mp e).resolve_left n
  have b := (Rat.mul_eq_zero.mp a).resolve_left m
  grind

/-- Jacobian times the p=2 odd component has generating function
    (2-d + dz)/(1-d)² in d=delta², z=t². -/
theorem odd_two (j z : Rat) :
    2*(j+1) + j*(z-1) = j+2+j*z := by grind

/-- X²=1-4P, T²=z/(1+z). -/
theorem switch (P z : Rat) :
    1+z - z*(1-4*P) = 1+4*z*P := by grind

/-- Twice the exponent of 1+z after this change, for doubled arc
    exponents x,y, denominators p,q, radial order j and outer power h. -/
theorem outer (x y p q j h e : Int) :
    (x+2*j+2*p)+(y+2*j+2*q)-2*h-2*j-2*e =
      x+y+2*(p+q)+2*j-2*h-2*e := by omega

/-- After changing the two logistic variables, X'= -2P and X²=1-4P. -/
theorem logistic (a X P : Rat) (h : X^2 = 1-4*P) :
    a*a*X^2 - 2*a*P = a^2 - 2*a*(2*a+1)*P := by grind

/-- C''(0) follows from the one-step beta recurrence. -/
theorem curvature (a b C I : Rat)
    (beta : (4*(a+b)+2)*I = (a+b)*C) :
    (2*(a+b)+1)*(a^2*C - 2*a*(2*a+1)*I) = -a*b*C := by grind

/-- Integrating the differential equation for the Mellin shift leaves
    the boundary multiple 2(a+b)-1. -/
theorem shift (a b l C J K : Rat)
    (h : (l+1)^2*K - (l+1)*C + (a+b)*(C-(l+1)*K) + a*b*K =
         l^2*J - l*C - (a+b)*(C-l*J) + a*b*J) :
    (l+1-a)*(l+1-b)*K - (l+a)*(l+b)*J = (1-2*(a+b))*C := by grind

def A (a b l : Rat) : Rat := (l-a)*(l-b)
def v (l C J : Rat) : Rat := l*J-C
def w (l C J : Rat) : Rat := l*v l C J

/-- Simultaneous capture of both Mellin moments by two telescopers. -/
theorem step (a b l C J K : Rat)
    (h : A a b (l+1)*K - (l+a)*(l+b)*J = (1-2*(a+b))*C) :
    let s := a+b
    let m := A a b (l+1)*K
    let q := A a b l*J
    m-q = C+2*s*v l C J ∧
    (l+1)*m-l*q = (2*l+1-s)*C+(2*s+1)*w l C J+s*v l C J+a*b*J := by
  dsimp [v, w]
  unfold A at *
  constructor <;> grind

def sums (L : Rat) (J : Nat → Rat) (f : Rat → Rat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sums L J f n + f (L+n) (J n)

/-- Exact finite endpoints, before taking the large-cutoff expansion. -/
theorem telescope (a b C L : Rat) (J : Nat → Rat)
    (h : ∀ i : Nat, A a b (L+i+1)*J (i+1) - (L+i+a)*(L+i+b)*J i =
         (1-2*(a+b))*C) (n : Nat) :
    let N := L+n
    let s := a+b
    let M := A a b N*J n
    let Q := A a b L*J 0
    let U := sums L J (fun _ x => x) n
    let V := sums L J (fun l x => v l C x) n
    let W := sums L J (fun l x => w l C x) n
    M-Q = (N-L)*C+2*s*V ∧
    N*M-L*Q = (N*N-s*N-L*L+s*L)*C+(2*s+1)*W+s*V+a*b*U := by
  induction n with
  | zero => simp [sums]; grind
  | succ i ih =>
    have e := step a b (L+i) C (J i) (J (i+1)) (h i)
    simp only [sums]
    constructor <;> grind

/-- Constant part of the second endpoint. E is the coefficient of N⁻³
    in J_N. The variables U and W have their harmonic tails subtracted. -/
theorem endpoint (a b L C E J U V W : Rat)
    (h : a*b*C+E-L*A a b L*J = (-L*L+(a+b)*L)*C+(2*(a+b)+1)*W+
             (a+b)*V+a*b*U) :
    (2*(a+b)+1)*W = A a b L*C+E-L*A a b L*J-(a+b)*V-a*b*U := by
  unfold A at *
  grind

/-- The subtracted harmonic coefficient in the raised unweighted sum. -/
theorem raised_tail (a b C E D : Rat) (pivot : 2*(a+b)+1 ≠ 0)
    (curv : (2*(a+b)+1)*E = -a*b*C)
    (beta : (4*(a+b)+2)*D = (a+b)*C) :
    2*a*(2*a+1)*D = a*a*C-E := by
  have hn : (2*(a+b)+1)*(2*a*(2*a+1)*D-a*a*C+E) = 0 := by grind
  have := (Rat.mul_eq_zero.mp hn).resolve_left pivot
  grind

/-- Raising through a simple pole, and the double odd insertion.
    H=1/(l-p) and T=J/(l-p). -/
theorem raise_pole (a l C J K H T p : Rat)
    (raise : 2*a*(2*a+1)*K = (a^2-l^2)*J+l*C)
    (hp : (l-p)*H = 1) (ht : T = J*H) :
    2*a*(2*a+1)*K*H = (a^2-p^2)*T-v l C J-p*J+p*C*H ∧
    w l C J*H = v l C J + p*J + p^2*T - p*C*H := by
  unfold w v
  constructor <;> grind

/-- Pole-to-finite mixing under the two regulator factors, with
    a common denominator d for both logarithms. -/
theorem mix (a b c X Y d x y : Rat) (hx : X = d*x) (hy : Y = d*y) :
    2*d^2*(c+b*(x+y)) + d^2*a*(x+y)^2 =
       2*d^2*c + 2*d*(b*X+b*Y) + a*(X^2+2*X*Y+Y^2) := by grind

/-- A and B here are doubled arc powers after raising them by i and j.
    Lambda is a doubled radial exponent. A reflected gamma singularity
    occurs only if one power is at most -lambda. -/
theorem reflected_support (r i j A B l : Int) (hr : 0 ≤ r)
    (a : -3 + 2*r + 2*i ≤ A) (b : -3 + 2*r + 2*j ≤ B)
    (h : 1 - 2*r ≤ l) :
    (A ≤ 0 ∨ A ≤ -l → i ≤ 1) ∧ (B ≤ 0 ∨ B ≤ -l → j ≤ 1) := by omega

theorem boundary_support (r i j A B : Int) (hr : 0 ≤ r)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (a : -3 + 2*r + 2*i ≤ A)
    (b : -3 + 2*r + 2*j ≤ B) (h : A+B ≤ 0) :
    (i ≤ 1 ∨ j ≤ 1) ∧ i ≤ 3 ∧ j ≤ 3 := by omega

/-- Vertices of shape X,Y have P degrees at most degree in z plus
    the fixed X²,Y² degrees. This remains true for regulator jets. -/
theorem precision (x y i j u t d n : Int) (hv : i ≤ x+u) (hw : j ≤ y+t)
    (ht : 0 ≤ t) (hd : d+u+t ≤ n) :
    i ≤ n-d+x ∧ j ≤ n-d+x+y-i := by omega

/-- Partial fraction step for poles at different shifts. -/
theorem difference (l p q f u v : Rat)
    (h : (l-q)*u = f) (g : (l-p)*v = f) :
    (q-p)*u*v = (u-v)*f := by grind

/-- Recursion for the rational geometric series used to divide by a
    linear polynomial in rho. The two premises are consecutive
    coefficient values of the inverse. -/
theorem inverse_step (h d c prev here : Rat) (hd : d ≠ 0)
    (eq : d*here = c-h*prev) :
    here = (c-h*prev)/d := by
  rw [← eq, Rat.mul_comm, Rat.mul_div_cancel hd]

/-- Shifting the second argument of the trigamma harmonic sum.
    Let H i = 1/(i+h). This identity includes the upper endpoint. -/
theorem shift_aux (H p D : Nat → Rat) (hp : ∀ i, p i-p (i+1) = D i)
    (n : Nat) :
    sums 0 (fun i => H (i+1)*p i) (fun _ x => x) n =
      sums 0 (fun i => H i*p i) (fun _ x => x) n - H 0*p 0 + H n*p n +
      sums 0 (fun i => H (i+1)*D i) (fun _ x => x) n := by
  induction n with
  | zero => simp [sums]; grind
  | succ i ih =>
    have h := hp i
    simp only [sums]
    grind

/-- Summation by parts for F(t+1)-F(t) = weight(t) and
    psi'(t)-psi'(t+1)=D(t). -/
theorem parts (F G p q w D : Rat) (hf : G-F = w) (hp : p-q = D) :
    w*p = G*q-F*p+G*D := by grind

/-- The arithmetic prefix for arbitrary rational moment data. -/
theorem parts_total (F p w D : Nat → Rat)
    (hf : ∀ i, F (i+1)-F i = w i) (hp : ∀ i, p i-p (i+1) = D i)
    (n : Nat) :
    sums 0 (fun i => w i*p i) (fun _ x => x) n =
      F n*p n-F 0*p 0 + sums 0 (fun i => F (i+1)*D i) (fun _ x => x) n := by
  induction n with
  | zero => simp [sums]; grind
  | succ i ih =>
    have h := parts _ _ _ _ _ _ (hf i) (hp i)
    simp only [sums]
    grind

/-- Both finite routes contain the same jet v of the two-loop sunset.
    An error d in it moves both by 64*4^n*d, written here with q=4^n.
    Agreement of the two routes therefore says nothing about v. -/
theorem shared_sunset (q v w x r s d : Rat) :
    4*(q*(16*(v+d)-24*w+4*x)+r) - 4*(q*(16*v-24*w+4*x)+r) = 64*q*d ∧
    -4*(-16*q*(v+d)-s) - -4*(-16*q*v-s) = 64*q*d := by
  constructor <;> grind

end Bulk
