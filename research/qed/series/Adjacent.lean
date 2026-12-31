import Std

/-! Algebra for the threshold projection. All complex analytic operations,
    Fourier/Weyl rules and their boundary conditions are outside this file. -/
set_option autoImplicit false
namespace Adjacent

/-- t^h exp(-A t) Q(t) with Q in ascending degree. -/
def derivative (h A : Rat) (q : List Rat) : List Rat :=
  match q with
  | [] => [0]
  | x::xs => h*x :: ((derivative (h+1) A xs).modify 0 (fun y => y-A*x))

/-- The moment uses Gamma(h) A^(-h) as its implicit common factor. -/
def gaussian (h A : Rat) : List Rat → Rat
  | [] => 0
  | x::xs => x + (h/A)*gaussian (h+1) A xs

theorem derivative_nonempty (h A : Rat) (q : List Rat) : derivative h A q ≠ [] := by
  cases q <;> simp [derivative]

theorem gaussian_modify (h A c : Rat) (p : List Rat) (hp : p ≠ []) :
    gaussian h A (p.modify 0 (fun y => y-c)) = gaussian h A p - c := by
  cases p with
  | nil => contradiction
  | cons x xs =>
    simp [gaussian, List.modify]
    grind

theorem total_derivative (h A : Rat) (ha : A ≠ 0) (q : List Rat) :
    gaussian h A (derivative h A q) = 0 := by
  induction q generalizing h with
  | nil => simp [derivative, gaussian] <;> grind
  | cons x xs ih =>
    rw [derivative, gaussian, gaussian_modify _ _ _ _ (derivative_nonempty _ _ _), ih]
    have eq : h/A * A = h := Rat.div_mul_cancel ha
    grind

/-- Construct the primitive from the bottom up, with no division by A. -/
theorem primitive_exists (h A : Rat) (ha : A ≠ 0)
    (hh : ∀ n : Nat, h + (n:Rat) ≠ 0) (x : Rat) (xs : List Rat)
    (zero : gaussian h A (x::xs) = 0) : ∃ q, derivative h A q = x::xs := by
  induction xs generalizing h x with
  | nil =>
      simp [gaussian] at zero
      have ex : x = 0 := by grind
      subst x
      exact ⟨[], rfl⟩
  | cons y ys ih =>
      have hn : h ≠ 0 := by have := hh 0; grind
      have hh' : ∀ n : Nat, h+1+(n:Rat) ≠ 0 := by
        intro n
        have := hh (n+1)
        grind
      let z := x/h
      let t := (y+A*z)::ys
      have ht : gaussian (h+1) A t = 0 := by
        have e1 : h/A*A = h := Rat.div_mul_cancel ha
        have e2 : z*h = x := Rat.div_mul_cancel hn
        rw [gaussian, gaussian] at zero
        unfold t
        rw [gaussian]
        have e3 : (h/A)*(y+A*z+(h+1)/A*gaussian (h+1+1) A ys) = 0 := by grind
        have e4 : h/A ≠ 0 := by grind
        exact (Rat.mul_eq_zero.mp e3).resolve_left e4
      obtain ⟨q,hq⟩ := ih (h+1) hh' (y+A*z) ht
      refine ⟨z::q, ?_⟩
      rw [derivative, hq]
      have e : z*h = x := Rat.div_mul_cancel hn
      simp [List.modify]
      grind

/-- Clear the spin-block denominator x² (x+l) (1+x)².
    a,d,c are the entries times x(x+l), with iP factored out of c. -/
def traceNum (x l : Rat) : Rat :=
  let a := 4*(x+l+1)*x
  let d := 4*(x+1)*(x+l)
  let c := x*(x+l)-1-l
  (a+x*c)*(a+x*c)+(d+x*c)*(d+x*c)-2*x*(c-a)*(c-d)

/-- Partial fractions without division by the field l. -/
theorem block_decomposition (x l : Rat) :
    (1-l)*traceNum x l =
      (1-l)*(2*x+2*l-6)*x*x*(x+l)*(1+x)*(1+x)
      -8*l*l*x*x*(x+l)*(1+x)
      +16*l*(1-l)*(x+l)*(1+x)*(1+x)
      +((2*(9*l*l-8*l+3))*x -2*(9*l*l+2*l+1)*(1-l))*x*(1+x)*(1+x) := by
  unfold traceNum
  grind

/-- Each paired state contributes its enclosed residue. -/
theorem add_blocks (l plus minus : Rat)
    (p : (1-l)*plus = 2*(9*l*l-8*l+3))
    (m : (1+l)*minus = 2*(9*l*l+8*l+3)) :
    (1-l*l)*(plus+minus) = 4*(3+l*l) := by
  have a := congrArg (fun z => (1+l)*z) p
  have b := congrArg (fun z => (1-l)*z) m
  grind

/-- Positive-degree coefficients of (3+4u)/(1-4u), including the
    Gamma quotient's factor 8. The constant term can have a UV correction. -/
theorem geometric (q : Nat → Rat) (seed : q 1 = 16)
    (step : ∀ n, q (n+2) = 4*q (n+1)) (n : Nat) :
    8 * q (n+1) = 32 * 4^(n+1) := by
  induction n with
  | zero => rw [seed]; grind
  | succ n ih =>
    rw [step, Rat.pow_succ]
    grind

/-- The central triangle rule, in a codomain such as meromorphic functions
    of the regulator. "step a c e" combines the two lowered integrals
    with their signed coefficients. The other side indices are held fixed. -/
def Triangle {R : Type} (step : Nat → Nat → Nat → R → R → R)
    (value : Nat → Nat → Nat → R) : Prop :=
  ∀ a c e, value a (c+1) (e+1) =
    step a (c+1) (e+1) (value (a+1) (c+1) e) (value (a+1) c (e+1))

/-- If the selected double branch has the massless-bubble boundary and
    kills tadpoles, the triangle rule forces equality with the G channel.
    No assumption about the analytic representation occurs in the induction. -/
theorem projection_unique {R : Type} (step : Nat → Nat → Nat → R → R → R)
    (selected channel : Nat → Nat → Nat → R)
    (s : Triangle step selected) (g : Triangle step channel)
    (noCenter : ∀ a e, selected a 0 e = channel a 0 e)
    (noPhoton : ∀ a c, selected a c 0 = channel a c 0) :
    selected = channel := by
  funext a c e
  induction c generalizing a e with
  | zero => exact noCenter a e
  | succ c ih =>
    induction e generalizing a with
    | zero => exact noPhoton a (c+1)
    | succ e inner =>
      rw [s a c e, g a c e, inner (a+1), ih (a+1) (e+1)]

/-- With two adjacent pairings, the loop weight 1/128 and z = 4 b²,
    this is the stripped multiplier of z^(n+2) zeta(3). -/
theorem adjacent_weight (q : Nat → Rat) (seed : q 1 = 16)
    (step : ∀ n, q (n+2) = 4*q (n+1)) (n : Nat) :
    2 * (8 * q (n+2)) / (128 * 4^(n+2)) = (1:Rat)/2 := by
  rw [geometric q seed step (n+1)]
  have p : (4:Rat)^(n+2) ≠ 0 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      rw [Rat.pow_succ]
      grind
  have nz : 128 * (4:Rat)^(n+2) ≠ 0 := by grind
  have eq := Rat.div_mul_cancel (a := 2 * (32 * 4^(n+2))) nz
  grind

theorem hundred_photon_adjacent (q : Nat → Rat) (seed : q 1 = 16)
    (step : ∀ n, q (n+2) = 4*q (n+1)) :
    2 * (8 * q 50) / (128 * 4^50) = (1:Rat)/2 :=
  adjacent_weight q seed step 48

end Adjacent
