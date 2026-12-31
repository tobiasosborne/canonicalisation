import Std

/-! Algebra of the crossed-pairing change of variables, phase lowering,
    and boundary subtraction. Integration and power counting are hypotheses. -/
set_option autoImplicit false
namespace Exchange

def cubic (a b c d : Rat) := a*b*c + a*b*d + a*c*d + b*c*d

def geom (a b c d x y : Rat) :=
  (a+b+c+d) + (a+b)*(c+d)*x + (a+d)*(b+c)*y + cubic a b c d*x*y

/-- The two photon derivatives of D multiply to C D + E². -/
theorem photon (a b c d x y : Rat) :
    ((a+b)*(c+d)+cubic a b c d*y) * ((a+d)*(b+c)+cubic a b c d*x) =
     cubic a b c d*geom a b c d x y + (a*c-b*d)*(a*c-b*d) := by
  simp only [geom, cubic]
  grind

/-- The infinitesimal alternating Möbius flow on A, B and L. -/
theorem linear_flow (a b c d : Rat) :
    (a*a-b*b+c*c-d*d) = (a-b+c-d)*(a+b+c+d)-2*(a*c-b*d) ∧
    (a*a-b*b)*(c+d)+(a+b)*(c*c-d*d) = (a-b+c-d)*(a+b)*(c+d) ∧
    (a*a-d*d)*(b+c)+(a+d)*(c*c-b*b) = (a-b+c-d)*(a+d)*(b+c) := by
  grind

/-- The same flow on E and C. -/
theorem nonlinear_flow (a b c d : Rat) :
    a*a*c+a*c*c+b*b*d+b*d*d = (a-b+c-d)*(a*c-b*d)+cubic a b c d ∧
    a*a*(b*c+b*d+c*d)-b*b*(a*c+a*d+c*d)+c*c*(a*b+a*d+b*d)-d*d*(a*b+a*c+b*c)
      = (a-b+c-d)*cubic a b c d := by
  simp only [cubic]
  grind

/-- Apply the flow twice to D^(-h), clearing D^(h+2).
    The input dxdy is the mixed derivative after this same clearing. -/
theorem phase (h φ D C E Dx Dy dxdy : Rat)
    (det : Dx*Dy = C*D + E*E)
    (mixed : dxdy = h*(h+1)*(Dx*Dy)-h*C*D) :
    4*dxdy - (2*h*((φ*E+C)*D-(h+1)*E*(φ*D-2*E)) + h*φ*(2*h*E*D))
      = 2*h*(2*h-1)*C*D := by
  rw [det] at mixed
  subst dxdy
  grind

/-- Conjugate through any carried power of C. -/
theorem conjugate (h j φ Cj F dF : Rat) :
    j*φ*Cj*F + Cj*dF + h*φ*Cj*F = Cj*(dF + (h+j)*φ*F) := by grind

/-- The exact correction discarded in the twice-transferred operator.
    R = E/D, Q = C/D, δ R = Q+2R². Every defect has an explicit ε
    and a factor vanishing on every UV face. -/
theorem adjoint_defect (e R Q P JP JJP : Rat) :
    JJP + 2*e*(R*JP-(Q+2*R*R)*P) + 2*e*R*(JP+2*e*R*P) =
    JJP + 4*e*R*JP - 2*e*Q*P + 4*e*(e-1)*R*R*P := by grind

/-- Binomial phase weight times the derivative transfer.
    The result is cleared of the nonzero integer pivots. -/
theorem transfer (j H w prev I contact J : Rat)
    (ratio : j*w = -H*prev)
    (ibp : 2*H*(2*H-1)*I = 4*contact-J) :
    2*j*(2*H-1)*(w*I) = prev*(J-4*contact) := by
  have a := congrArg (fun z => 2*(2*H-1)*I*z) ratio
  have b := congrArg (fun z => prev*z) ibp
  grind

/-- Laurent multiplication through finite order. -/
theorem evanescent (m2 m1 m0 c0 c1 c2 e : Rat) :
    (m2+m1*e+m0*e*e)*(c0+c1*e+c2*e*e) =
    m2*c0 + (m1*c0+m2*c1)*e + (m0*c0+m1*c1+m2*c2)*e*e +
    (m0*c1+m1*c2+m0*c2*e)*e*e*e := by grind

/-- A logarithmic vertex multiplied by the difference of two sunsets.
    The pole and constant have cancelled in that difference. -/
theorem triangle_residue (d e s u v : Rat) (hd : d=4-2*e) :
    -(d-2)*(d-2)*(s+e*u) + 2*(2-e)*s =
    e*(6*s-4*u+e*(8*u-4*s)-4*e*e*u) ∧
    v - 4*s = v + (-s) + (-s) + (-s) + (-s) := by
  subst d
  grind

/-- Densities used in the five-shrinking-line argument. S is s_long/t_long.
    An internal spectator pair carries factor S on the minor, whereas
    a pair hitting the long edge carries it only on the determinant. -/
theorem self_energy (S I W U R : Rat) (h : R*U=W) (recip : I*S=1) :
    R*(S*U)=S*W ∧ (I*R)*(S*U)=W := by
  subst W
  have hh := congrArg (fun z => z*(R*U)) recip
  grind

/-- Abstract Horner fold including its accumulated independent boundary.
    The integral value may be any one Laurent channel. -/
structure Lowering (P : Type) where
  add : P → P → P
  bulk : Nat → P → P
  boundary : Nat → P → Rat
  measure : Nat → P → Rat
  linear : ∀ j p q, measure j (add p q) = measure j p + measure j q
  step : ∀ j p, measure (j+1) p = measure j (bulk j p) + boundary j p

variable {P : Type} (r : Lowering P) (input : Nat → P)

def horner : Nat → P → Rat
  | 0, p => r.measure 0 (r.add (input 0) p)
  | j+1, p =>
    let q := r.add (input (j+1)) p
    horner j (r.bulk j q) + r.boundary j q

def direct : Nat → Rat
  | 0 => r.measure 0 (input 0)
  | j+1 => direct j + r.measure (j+1) (input (j+1))

theorem horner_exact (n : Nat) (p : P) :
    horner r input n p = direct r input n + r.measure n p := by
  induction n generalizing p with
  | zero => simp [horner, direct, r.linear]
  | succ j ih =>
    simp only [horner, direct, ih]
    rw [Rat.add_assoc, ← r.step, r.linear, Rat.add_assoc]

/-- At fixed Wick rank k no exponent above k+1 is needed on either photon. -/
theorem bounded_photons (j k p q : Nat) (hp : p ≤ k) (hq : q ≤ k) :
    k+1-p ≤ k+1 ∧ k+1-q ≤ k+1 ∧ p-1 ≤ k ∧ q-1 ≤ k ∧
    j < j+1 := by omega

end Exchange
