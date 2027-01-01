import Std

/-! Local ABAB subtraction. The measure, leading spin trace, sector estimates
and standard integrals are analytic inputs, made explicit in README.md. -/
set_option autoImplicit false
namespace Subtraction

-- Bits of a mask label a,b,c,t,u,v in increasing order.
def count (s : Nat) := (s &&& 1) + (s/2 &&& 1) + (s/4 &&& 1) +
  (s/8 &&& 1) + (s/16 &&& 1) + (s/32 &&& 1)

def val (s : Nat) (support : List Nat) :=
  support.foldl (fun low term => min low (count (s &&& term))) 7

def margins (s : Nat) :=
  let u := val s [56,28,26,14,52,50,38,49,37,21,19,7,42,41,13,11,62,55,61,59]
  let a := val s [48,36,40,52,56,60,12]
  let b := val s [24,48,17,9,56,49,57]
  let c := val s [51,49,50,48,34,33,3]
  let t := val s [48,20,18,6,54,52,50]
  let x := val s [50,48,58,56,10]
  let y := val s [49,48,53,52,5]
  let k := count s + (if s &&& 15 == 15 then 4 else 0)
  [(k, 2*u), (k+a, 3*u), (k+b, 3*u), (k+c, 3*u), (k+t, 3*u),
   (k+x, 3*u), (k+y, 3*u), (k+a+c, 4*u), (k+b+t, 4*u), (k+x+y, 4*u)]

def faces := [19,38,28,41,62,61,59,55]

def census (s : Nat) : Bool :=
  let m := margins s
  m.all (fun v => v.2 ≤ v.1) &&
  (m.any (fun v => v.1 == v.2) == faces.contains s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem all_faces : ((List.range 63).map Nat.succ).all census = true := by decide +kernel

theorem marginal (s : Nat) (hs : s ∈ (List.range 63).map Nat.succ) :
    (margins s).all (fun v => v.2 ≤ v.1) = true ∧
    (margins s).any (fun v => v.1 == v.2) = faces.contains s := by
  have := List.all_eq_true.mp all_faces s hs
  simpa [census] using this

/-- Two overlapping children of a parent. The residual vanishes at all
marginal faces if their leading terms agree. The cross-products never occur. -/
theorem forest {K : Type} [Lean.Grind.CommRing K] (x t p n : K) :
    x = (x - 4*t - 4*p + 8*n) + 4*(t+p-2*n) := by grind

theorem overlap (t p n : Rat) (h : p=n) : t-t-p+n=0 := by grind
theorem artificial (t n : Rat) (h : t=n) : -t+n=0 := by grind

/-- Physical and spectator long slash. The gamma recurrence then
absorbs precisely the continued coefficient, including d-4. -/
theorem long_slash (n e g : Rat) :
    (4*(1-n) + ((4-2*e)-4))*g = -2*((2*n-2+e)*g) := by grind

theorem hard (A C b a c : Rat) :
    (A+b)*(C+b)-b*b = A*C+b*(A+C) ∧
    (A+b)*(C-c)+a*b = (A+b)*C-(A+b)*c+a*b ∧
    a*c-(A-a)*(C-c) = A*c+C*a-A*C := by grind

/-- The numerators are affine in a,c at fixed A,C. Substitute their
means after integrating the two uniform fractions. -/
theorem means (A C b : Rat) :
    let a := A/2
    let c := C/2
    let p := (A+b)*(C-c)+a*b
    let q := (C+b)*(A-a)+b*c
    let r := a*c-(A-a)*(C-c)
    r = 0 ∧ 2*(C*p+A*q) = (A+C)*(A*C+b*(A+C)) := by
  dsimp
  grind

/-- Zeroth and first b moments by the affine substitution in Δ.
Clear h(h-1) and the two copies of A+C. -/
theorem b_moment (h g : Rat) :
    h*g - (h-1)*g = g := by grind

/-- Ratio of the beta moments of x(1-x) and 1, with x=A/(A+C). -/
theorem beta_step (e m₀ m₁ m₂ : Rat)
    (first : 2*m₁=m₀) (second : (1+2*e)*m₂=(1+e)*m₁) :
    2*(1+2*e)*(m₁-m₂)=e*m₀ := by grind

structure Jet where
  a : Rat
  b : Rat
  c : Rat
  deriving DecidableEq, Repr

def add (x y : Jet) : Jet := ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def mul (x y : Jet) : Jet :=
  ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.b*y.b+x.c*y.a⟩

def scale (s : Rat) (x : Jet) := mul ⟨s,0,0⟩ x

def h : Jet := ⟨2,-1,0⟩
def d : Jet := ⟨4,-2,0⟩
def m : Jet := ⟨2,-2,0⟩
def f : Jet := add (mul d d) (add (scale (-6) d) ⟨4,0,0⟩)
def triangle : Jet := ⟨-1,3/2,-1/4⟩
def parent : Jet := ⟨-6,15,-9/2⟩
def nested : Jet := ⟨-6,11,-9/2⟩
def residual : Jet := ⟨6,-7,9/2⟩

theorem jets :
    let r := Jet.mk 2 4 0
    let q := Jet.mk 1 (-1) 0
    mul (scale 2 h) triangle = scale (-1) (mul m m) ∧
    mul (mul h (mul q r)) parent =
      add (mul (mul (mul m m) (add (scale (-1) d) (scale (1/2) m))) (mul q r))
        (scale (-1) (mul (mul d f) ⟨0,1,0⟩)) ∧
    nested = mul (scale 2 triangle) (add d (scale (-1/2) m)) ∧
    residual = add parent (scale (-2) nested) := by decide +kernel

theorem unique (u x y : Jet) (nz : u.a ≠ 0) (eq : mul u x = mul u y) : x=y := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨p,q,r⟩ := x
  obtain ⟨l,m,n⟩ := y
  simp only [mul,Jet.mk.injEq] at eq
  change a ≠ 0 at nz
  have h₀ : a*(p-l)=0 := by grind
  have h₁ : p=l := by grind
  have h₂ : a*(q-m)=0 := by grind
  have h₃ : q=m := by grind
  have h₄ : a*(r-n)=0 := by grind
  grind

def regulator (p : Rat) (one two : Jet) :=
  scale 4 (add (mul ⟨16,-24,4⟩ two) (mul residual (mul ⟨-p,2,0⟩ one)))

theorem restore (p : Rat) (one two : Jet) :
    let g := mul ⟨-p,2,0⟩ one
    scale 4 (add (mul triangle (scale (-16) two))
      (add (mul parent g) (scale (-2) (mul nested g)))) = regulator p one two := by
  simp only [scale,mul,add,regulator,parent,nested,residual,triangle,Jet.mk.injEq]
  grind

theorem prediction (p onShell : Rat) (one two : Jet)
    (pole : two.a = 3*p*one.a/4)
    (mass : two.b = onShell + (p-3/2)*one.a + 3*p*one.b/4) :
    (regulator p one two).a = 24*p*one.a ∧
    (regulator p one two).b = 64*onShell + 20*p*one.a - 48*one.a + 24*p*one.b := by
  simp only [scale,mul,add,regulator,residual]
  grind

theorem mutation (p e : Rat) (one two : Jet) :
    regulator p one ⟨two.a,two.b,two.c+e⟩ =
    add (regulator p one two) ⟨0,0,64*e⟩ := by
  simp only [scale,mul,add,regulator,residual,Jet.mk.injEq]
  grind

example : scale 16 (regulator (-4) ⟨1/240,1/240,0⟩ ⟨-1/80,-3/320,671/25920⟩) =
    ⟨-32/5,176/15,13976/405⟩ := by decide +kernel

end Subtraction
