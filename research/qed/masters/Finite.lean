import Std
/-! An integer cross-multiplication check for the four saved Laurent claims.
A Jet stores all five coefficients modulo e^5, low order first. -/
set_option autoImplicit false
namespace FinitePart

structure Jet where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  deriving DecidableEq, Repr

def plus (x y : Jet) : Jet :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d, x.e+y.e⟩

def times (x y : Jet) : Jet :=
  ⟨x.a*y.a, x.a*y.b + x.b*y.a, x.a*y.c + x.b*y.b + x.c*y.a,
   x.a*y.d + x.b*y.c + x.c*y.b + x.d*y.a,
   x.a*y.e + x.b*y.d + x.c*y.c + x.d*y.b + x.e*y.a⟩

/-- A nonzero leading denominator makes the checked five coefficients unique. -/
theorem cancel (q x y : Jet) (nz : q.a ≠ 0) (eq : times q x = times q y) : x = y := by
  obtain ⟨a,b,c,d,e⟩ := x
  obtain ⟨f,g,h,i,j⟩ := y
  simp only [times, Jet.mk.injEq] at eq
  obtain ⟨e0,e1,e2,e3,e4⟩ := eq
  have ha := Int.eq_of_mul_eq_mul_left nz e0
  subst f
  have hb : b = g := Int.eq_of_mul_eq_mul_left nz (by omega)
  subst g
  have hc : c = h := Int.eq_of_mul_eq_mul_left nz (by omega)
  subst h
  have hd : d = i := Int.eq_of_mul_eq_mul_left nz (by omega)
  subst i
  have he : e = j := Int.eq_of_mul_eq_mul_left nz (by omega)
  subst j
  rfl

/-- Evaluate P(4−2e) through degree five. The sixth coefficient is needed
only to cancel a simple zero of a denominator at d=4. -/
structure Six where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

def shift : List Int → Six
  | [] => ⟨0,0,0,0,0,0⟩
  | x :: xs =>
    let p := shift xs
    ⟨x+4*p.a,4*p.b-2*p.a,4*p.c-2*p.b,4*p.d-2*p.c,4*p.e-2*p.d,4*p.f-2*p.e⟩

def scaled (p q : List Int) : Jet × Jet :=
  let n := shift p
  let z := shift q
  if z.a == 0 then
    (⟨n.a,n.b,n.c,n.d,n.e⟩, ⟨z.b,z.c,z.d,z.e,z.f⟩)
  else
    (⟨0,n.a,n.b,n.c,n.d⟩, ⟨z.a,z.b,z.c,z.d,z.e⟩)

def const (k : Int) : Jet := ⟨k,0,0,0,0⟩
def cube : Jet := ⟨-1,3,-3,1,0⟩

/-- Each pair gives e·(coefficient). M must be regular. In units of
1/48, evaluate (T,M,N)/T. Separate the rational and zeta(3) channels. -/
def check (t m n : Jet × Jet) (den : Int) (rat zeta : Jet) : Bool :=
  let q := times (times (times t.2 m.2) n.2) cube
  let a := times (times t.1 m.2) n.2
  let b := times (times t.2 m.1) n.2
  let c := times (times t.2 m.2) n.1
  let r := plus (times a (const 48)) (plus (times b ⟨-16,-8,20,158,0⟩)
                                         (times c ⟨-96,-80,-24,412,2282⟩))
  let z := plus (times b ⟨0,0,0,-128,0⟩) (times c ⟨0,0,0,0,-1792⟩)
  let common := times (const 48) q
  den != 0 && q.a != 0 && m.1.a == 0 &&
    decide (times (const den) r = times common rat) &&
    decide (times (const den) z = times common zeta)

theorem check_unique (t m n : Jet × Jet) (den : Int) (r z r' z' : Jet)
    (x : check t m n den r z = true) (y : check t m n den r' z' = true) :
    r = r' ∧ z = z' := by
  simp only [check, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at x y
  obtain ⟨⟨⟨⟨_, nz⟩,_⟩,rx⟩,zx⟩ := x
  obtain ⟨⟨_,ry⟩,zy⟩ := y
  constructor
  · apply cancel _ _ _ _ (rx.symm.trans ry)
    simp only [times, const] at nz ⊢
    omega
  · apply cancel _ _ _ _ (zx.symm.trans zy)
    simp only [times, const] at nz ⊢
    omega

end FinitePart
