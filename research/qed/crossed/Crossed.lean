import Std
/-! Mixed-cut identities and a kernel checker for the all-order angular sum. -/
set_option autoImplicit false
namespace Crossed

/-- Four times the determinant of the three momentum vectors on U=V=0. -/
theorem gram_cut (a b c h : Rat) :
    -(a-1)*(a+h-b-c)^2 + (b-a)*(c-a)*(a+h-b-c) =
      (a+h-b-c)*(a+h-a*h-b-c+b*c) := by grind

theorem chart (t x : Rat) :
    (t*x+t*(1-x))*(t*x+t*(1-x)-t*x*(t*(1-x))) =
      t^2*(1-t*(x*(1-x))) := by grind

/-- The two beta factors have at most one singular end of the x interval. -/
theorem endpoint (a b c h q : Int) (uv : 4 < a+b+c+h)
    (bq : b-1 ≤ q) (cq : c-1 ≤ q) :
    0 < a+h+2*q-2 ∧ ¬ (a+q ≤ 1 ∧ h+q ≤ 1) ∧
    (h+q ≤ 1 → b+h ≤ 2 ∧ c+h ≤ 2) := by omega

/-- The shifts below are the exponents in the angular and Laplace factors. -/
theorem truncate (y h z b c d i j l : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hl : 0 ≤ l)
    (pb : -2 ≤ y+h-b-d) (pc : -2 ≤ z+h-c-d)
    (ab : (y+i+1-b+l) + (h+j+1-d) ≤ 2)
    (ac : (z+j+1-c) + (h+j+1-d) ≤ 2) :
    i ≤ 2 ∧ j ≤ 1 ∧ l ≤ 2 := by omega

theorem degree_bound (a b c h : Int) (uv : 6 ≤ a+b+c+h)
    (low : -1 ≤ h) (ab : b+h ≤ 2) (ac : c+h ≤ 2) :
    1 ≤ a ∧ (h = 1 → 3 ≤ a) ∧ (a = 1 → b = 3 ∧ c = 3 ∧ h = -1) := by omega

/-- The two marked momenta in the same pair have null difference. -/
theorem angular_square (a b : Rat) :
    4*((a-1)*(b-1)-((a+b-2)/2)^2) = -(a-b)^2 := by grind

theorem angular_cross (a b c h : Rat) :
    (b+c-2)*(a+h-2)-(a+c-2)*(b+h-2) = (a-b)*(c-h) := by grind

/-- Expanding t!/(t-d) one step, with t! supplied as t·u.
    The second term has both parameters decreased by one. -/
theorem factorial_split (t d u : Rat) : t*u = (t-d)*u + d*u := by grind

/-! An integer row is active from its starting index. Its coefficient
    multiplies a product of X+s, with X=2k. All common denominators have
    already been cleared. The checker compares neither limits nor samples. -/
structure Row where
  start : Nat
  weight : Int
  shifts : List Int

def factors (x : Int) : List Int → Int
  | [] => 1
  | s :: ss => (x+s)*factors x ss

def total (k : Nat) : List Row → Int
  | [] => 0
  | r :: rs => (if r.start ≤ k then r.weight*factors (2*k) r.shifts else 0) + total k rs

def eval (x : Int) : List Int → Int
  | [] => 0
  | a :: p => a + x*eval x p

def plus : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def scale (s : Int) : List Int → List Int
  | [] => []
  | a::p => s*a::scale s p

def expand (c : Int) : List Int → List Int
  | [] => [c]
  | s::ss =>
    let p := expand c ss
    plus (scale s p) (0::p)

def polynomial : List Row → List Int
  | [] => []
  | r::rs => plus (expand r.weight r.shifts) (polynomial rs)

theorem eval_plus (x : Int) (p q : List Int) : eval x (plus p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [plus, eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, eval]
    | cons b q => rw [plus, eval, ih, eval, eval]; grind

theorem eval_scale (s x : Int) (p : List Int) : eval x (scale s p) = s*eval x p := by
  induction p with
  | nil => simp [scale, eval]
  | cons a p ih => rw [scale, eval, eval, ih]; grind

theorem eval_expand (w x : Int) (ss : List Int) :
    eval x (expand w ss) = w * factors x ss := by
  induction ss with
  | nil => simp [expand, eval, factors]
  | cons s ss ih =>
    simp only [expand, eval_plus, eval_scale, eval, ih, factors]
    grind

theorem tail (rs : List Row) (k : Nat) (active : ∀ r ∈ rs, r.start ≤ k) :
    total k rs = eval (2*k) (polynomial rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [total, ite_eq_left (active r (by simp)), polynomial, eval_plus, eval_expand,
      ih (fun s h => active s (by simp [h]))]

theorem eval_zero (p : List Int) (x : Int) (hz : ∀ c ∈ p, c = 0) : eval x p = 0 := by
  induction p with
  | nil => rfl
  | cons c cs ih => rw [eval, hz c (by simp), ih (fun a h => hz a (by simp [h]))]; simp

def check (rs : List Row) (n : Nat) : Bool :=
  rs.all (fun r => decide (r.start ≤ n)) &&
  (List.range n).all (fun k => decide (total k rs = 0)) &&
  (polynomial rs).all (fun c => decide (c = 0))

theorem sound (rs : List Row) (n : Nat) (ok : check rs n = true) (k : Nat) :
    total k rs = 0 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at ok
  obtain ⟨⟨ha,hb⟩,hc⟩ := ok
  by_cases h : k < n
  · exact hb k h
  · rw [tail rs k (fun r hr => Nat.le_trans (ha r hr) (by omega))]
    exact eval_zero _ _ hc

example : check [⟨0,1,[1]⟩,⟨0,-1,[0]⟩,⟨0,-1,[]⟩] 1 = true := by decide
example : check [⟨0,1,[1]⟩,⟨0,-1,[0]⟩,⟨1,-1,[]⟩] 1 = false := by decide
example : check [⟨0,1,[1]⟩,⟨0,-2,[0]⟩,⟨0,-1,[]⟩] 1 = false := by decide

end Crossed

namespace Crossed

/-- Simplify the four angular rows. p=cosh² t, h=coth t, s=sinh(2t). -/
theorem functions (t h y p s : Rat) (inv : h*y=1) (hyp : p*h=h+s/2) :
    let a := t*h
    let b := -1+t*y
    let c := -1/3+y^2*b
    let h1 := 1-h^2
    let h2 := 2*h^3-2*h
    let h3 := -6*h^4+8*h^2-2
    (-32*p+24*a = -32*p+24*t*h) ∧
    h*(32*p+80*a-32*b-168) = 16*s-104*h+48*t-80*t*h1 ∧
    h^2*(96*a-96*b-184+72*y^2) = 48*t*h2-16+88*h1 ∧
    h^3*(48*a-64*b+16*c-320/3+64*y^2) = -8*t*h3-24*h2 := by
  dsimp
  have inv2 : h^2*y^2 = 1 := by grind
  have inv3 : h^3*y^3 = 1 := by grind
  grind

/-- D³F₀ + D²F₁ + DF₂ + F₃, using (cosh² t)'''=4 sinh(2t). -/
theorem by_parts (t s h2 h3 : Rat) :
    (-128*s+24*(t*h3+3*h2)) + (64*s-104*h2-80*(t*h3+2*h2)) +
    (48*(t*h3+h2)+88*h2) + (-8*t*h3-24*h2) =
    -16*t*h3-80*h2-64*s := by grind

/-- Factorials and the four cut orientations are included in M.
    Input j=(2n-3)!, u=2^(2n-3)/j. -/
theorem final_coefficient (n j u h : Rat) :
    let m := (2*n-1)*(2*n-2)
    3*j*(-16*m*(2*n-3)*h - 80*m*h - 64*u) =
     -96*(n+1)*(m*j)*h - 24*(8*j*u) := by
  dsimp
  grind

theorem cancellation (n f h p : Rat) :
    let g := (-96*(n+1)*f*h-24*p)/3
    2*(32*p)+8*g = -256*(n+1)*f*h := by
  dsimp
  grind

end Crossed
