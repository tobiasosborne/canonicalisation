import Std

/-! Reduction of the single-level integrations. Analytic premises are
the integration-by-parts identities, the beta shift and the two seeds
of its Laurent expansion. -/
set_option autoImplicit false
namespace Adjacent.Radial

/-- Row k has denominator exponent k+1. Arguments r, u stand for
1/x and 1/(1+x), L is log(1+x). Only the first three entries of
row 0 are needed, but the recursion is defined for all i. -/
def lambdaMoment (r u L : Rat) : Nat → Nat → Rat
  | 0,0 => L*r
  | 0,i+1 => r*(1/((i:Rat)+1) - lambdaMoment r u L 0 i)
  | k+1,0 => r*(1-u^(k+1))/((k:Rat)+1)
  | k+1,i+1 => r*(((i:Rat)+1)*lambdaMoment r u L k i-u^(k+1))/((k:Rat)+1)

structure LambdaIBP (r u L : Rat) (m : Nat → Nat → Rat) : Prop where
  start : m 0 0 = L*r
  first : ∀ i, m 0 (i+1) = r*(1/((i:Rat)+1)-m 0 i)
  edge : ∀ k, m (k+1) 0 = r*(1-u^(k+1))/((k:Rat)+1)
  step : ∀ k i, m (k+1) (i+1) = r*(((i:Rat)+1)*m k i-u^(k+1))/((k:Rat)+1)

theorem lambda_exact (r u L : Rat) (m : Nat → Nat → Rat) (ibp : LambdaIBP r u L m) :
    m = lambdaMoment r u L := by
  funext k i
  induction k generalizing i with
  | zero =>
    induction i with
    | zero => rw [ibp.start,lambdaMoment]
    | succ i ih => rw [ibp.first,lambdaMoment,ih]
  | succ k ih =>
    cases i with
    | zero => rw [ibp.edge,lambdaMoment]
    | succ i => rw [ibp.step,lambdaMoment,ih]

/-- Divide a coefficient list, starting at an arbitrary common Laurent
offset, by 1-w. A vanishing last prefix sum is the exact remainder check. -/
def prefixSum (a : Nat → Rat) : Nat → Rat
  | 0 => 0
  | i+1 => prefixSum a i + a i

theorem divide_exact (a : Nat → Rat) (n : Nat) :
    (∀ i, prefixSum a (i+1) - prefixSum a i = a i) ∧
    ((∃ b : Nat → Rat, b 0 = 0 ∧ b n = 0 ∧ ∀ i < n, b (i+1)-b i = a i) ↔
      prefixSum a n = 0) := by
  have eq (i : Nat) : prefixSum a (i+1) - prefixSum a i = a i := by
    rw [prefixSum]
    grind
  refine ⟨eq,?_,fun h => ⟨prefixSum a,rfl,h,fun i _ => eq i⟩⟩
  rintro ⟨b,hb,hn,step⟩
  have forced (i : Nat) (hi : i ≤ n) : prefixSum a i = b i := by
    induction i with
    | zero => exact hb.symm
    | succ i ih =>
      rw [prefixSum,ih (by omega),←step i (by omega)]
      grind
  exact (forced n (by omega)).trans hn

/-- Ordinary coefficients in λ, prior to multiplying by j!. -/
structure Three where
  a : Rat
  b : Rat
  c : Rat

def plus (x y : Three) : Three := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def scale (q : Rat) (x : Three) : Three := ⟨q*x.a,q*x.b,q*x.c⟩
def shift (x : Three) : Three := ⟨0,x.a,x.b⟩

/-- (q+1-λ)B(q+1,1-λ)=q B(q,1-λ). Here u=1/q,
v=1/(q+1), h=H_q, t=H_q^(2). -/
def positive (u h t : Rat) : Three := ⟨u,u*h,u*(h*h+t)/2⟩

theorem positive_step (q u v h t : Rat) (hu : q*u = 1) (hv : (q+1)*v = 1) :
    let x := positive u h t
    let y := positive v (h+v) (t+v*v)
    scale (q+1) y = plus (scale q x) (shift y) := by
  simp only [scale,plus,positive,shift,Three.mk.injEq]
  grind

/-- At exponent -1-q, B(s-q,1-λ) has residue R and constant C at s=0.
For q>0 use u=1/q, h=H_(q-1), t=H_(q-1)^(2). -/
structure Laurent where
  r : Three
  c : Three

def start (z₂ z₃ : Rat) : Laurent := ⟨⟨1,0,0⟩,⟨0,z₂,z₃⟩⟩
def negative (u h t z₂ : Rat) : Laurent :=
  ⟨⟨0,u,u*h⟩,⟨-u,u*(u-h),u*(h*(h+u)-3*(h*h-t)/2+z₂)⟩⟩

/-- Clear the beta shift (q+1-s)B(s-q-1,1-λ)=(q+λ-s)B(s-q,1-λ).
Both the pole and the finite term are essential. -/
def BetaStep (q : Rat) (x y : Laurent) : Prop :=
  scale (q+1) y.r = plus (scale q x.r) (shift x.r) ∧
  plus (scale (q+1) y.c) x.r = plus (plus (scale q x.c) (shift x.c)) y.r

theorem negative_seed (z₂ z₃ : Rat) :
    BetaStep 0 (start z₂ z₃) (negative 1 0 0 z₂) := by
  simp only [BetaStep,start,negative,scale,shift,plus,Three.mk.injEq]
  grind

theorem negative_step (q u v h t z₂ : Rat) (hu : q*u = 1) (hv : (q+1)*v = 1) :
    BetaStep q (negative u h t z₂) (negative v (h+u) (t+u*u) z₂) := by
  have rel : u*v = u-v := by
    have := congrArg (fun z => z*v) hu
    have := congrArg (fun z => z*u) hv
    grind
  simp only [BetaStep,negative,scale,shift,plus,Three.mk.injEq]
  grind

theorem beta_unique (q : Rat) (x y z : Laurent) (pivot : q+1 ≠ 0)
    (a : BetaStep q x y) (b : BetaStep q x z) : y = z := by
  have cancel (u v : Three) (eq : scale (q+1) u = scale (q+1) v) : u = v := by
    cases u
    cases v
    simp only [scale,Three.mk.injEq] at *
    grind
  have eq := cancel y.r z.r (a.1.trans b.1.symm)
  have st := a.2
  rw [eq,←b.2] at st
  have eq' : scale (q+1) y.c = scale (q+1) z.c := by
    simp only [plus,scale,Three.mk.injEq] at st ⊢
    grind
  have := cancel y.c z.c eq'
  cases y
  cases z
  grind

/-- Euler–Maclaurin includes both signs. The half endpoint vanishes
after extracting an even order. -/
theorem paired_boundary (w j t r : Rat) (fac : j*r = 1) :
    (-w/2-w*(-1)/2) - 2*t*r/2 = -t/j := by grind

/-- For negative exponents write m=-1-q. A row is w^m (a+bL+cL²).
Nonnegative exponents give no periods. -/
structure Row where
  q : Nat
  p : Three

def weighted (r : Row) (b : Three) :=
  r.p.a*b.a + r.p.b*b.b + 2*r.p.c*b.c

def term (h t : Nat → Rat) (z₂ z₃ : Rat) (r : Row) :=
  match r.q with
  | 0 => weighted r (start z₂ z₃).c
  | q+1 => weighted r (negative (1/((q:Rat)+1)) (h q) (t q) z₂).c

def total (h t : Nat → Rat) (z₂ z₃ : Rat) : List Row → Rat
  | [] => 0
  | r::rs => term h t z₂ z₃ r + total h t z₂ z₃ rs

/-- Coefficient of w^q in L=-log(1-w). -/
def logTaylor : Nat → Rat
  | 0 => 0
  | q+1 => 1/((q:Rat)+1)

/-- Ordinary residue of the derivative in L, after Taylor substitution. -/
def linearRes : List Row → Rat
  | [] => 0
  | r::rs => (if r.q = 0 then r.p.b else 0) +
              2*r.p.c*logTaylor r.q + linearRes rs

/-- Ordinary residue of the quadratic log coefficient. -/
def squareRes : List Row → Rat
  | [] => 0
  | r::rs => (if r.q = 0 then r.p.c else 0) + squareRes rs

theorem periods (h t : Nat → Rat) (z₂ z₃ : Rat) (rs : List Row) :
    total h t z₂ z₃ rs = total h t 0 0 rs + z₂*linearRes rs + 2*z₃*squareRes rs := by
  induction rs with
  | nil => simp only [total,linearRes,squareRes]; grind
  | cons r rs ih =>
    rw [total,ih,total,linearRes,squareRes]
    cases r with
    | mk q p =>
      cases q <;> simp [term,weighted,negative,start,logTaylor] <;> grind

/-- A direct endpoint replay check. The m=-2 log² term contributes ζ(2)
and the m=-1 log² term contributes ζ(3). -/
example (z₂ z₃ : Rat) (h t : Nat → Rat) :
    let rs : List Row := [⟨1,⟨0,0,1⟩⟩,⟨0,⟨0,-2,8⟩⟩]
    2*(total h t z₂ z₃ rs - total h t 0 0 rs) = 32*z₃ := by
  dsimp only
  rw [periods h t z₂ z₃]
  simp [linearRes,logTaylor,squareRes]
  grind

end Adjacent.Radial
