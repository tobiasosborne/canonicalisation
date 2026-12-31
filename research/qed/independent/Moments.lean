import Std

/-! Independent moment reconstruction. Coefficient equations of the
    analytic kernels and the signed dual moments are inputs. -/
set_option autoImplicit false
namespace Independent.Moments

/-- D=delta², q=t². Squaring sinh on the signed branch leaves a
    single inverse square root. The second identity is the v=2 numerator. -/
theorem radial_polynomials (D q : Rat) :
    let N := 1 + D*(q-1)/2
    4*(N^2-(1-D)) = D*(4*q+D*(q-1)^2) ∧
    2*N^2-(1-D) = 1+(2*q-1)*D+(q-1)^2*D^2/2 := by grind

/-- Test the coefficients of the single inverse square root against t^(2h).
    Multiplication by (t-1/t)^2 is a second difference in h. -/
def Jacobian (M : Int → Rat) (J : Nat → Int → Rat) : Prop :=
  (∀ h, J 0 h = M h) ∧ ∀ (j : Nat) (h : Int),
    8*((j : Rat)+1)*J (j+1) h =
    -(2*(j : Rat)+1)*(J j (h+1) - 2*J j h + J j (h-1))

private theorem cancel (a x y : Rat) (pos : 0 < a) (eq : a*x = a*y) : x = y := by
  have zero : a*(x-y) = 0 := by grind
  have := (Rat.mul_eq_zero.mp zero).resolve_left (by grind)
  grind

theorem jacobian_unique (M : Int → Rat) (X Y : Nat → Int → Rat)
    (hx : Jacobian M X) (hy : Jacobian M Y) : X = Y := by
  funext j
  induction j with
  | zero => exact funext (fun h => (hx.1 h).trans (hy.1 h).symm)
  | succ j ih =>
    funext h
    have nonneg : 0 ≤ (j : Rat) := Rat.natCast_nonneg
    apply cancel (8*((j : Rat)+1)) _ _ (by grind)
    rw [hx.2, hy.2, ih]

/-- At the first correction, omitting the negative moment changes the
    answer by M(-1)/8 even on a constant test. -/
theorem missing_negative (M : Int → Rat) (J : Nat → Int → Rat)
    (h : Jacobian M J) : -(M 1 - 2*M 0)/8 - J 1 0 = M (-1)/8 := by
  have a := h.2 0 0
  change 8*((0:Nat)+1 : Rat)*J 1 0 =
    -(2*((0:Nat):Rat)+1)*(J 0 1 - 2*J 0 0 + J 0 (-1)) at a
  rw [h.1, h.1, h.1] at a
  grind

def Arc (f α : Rat) (y : Nat → Rat) : Prop :=
  y 0 = 1 ∧ y 1 = f ∧ ∀ j : Nat, ((j:Rat)+2)*y (j+2) =
    f*y (j+1) + ((j:Rat)+2*α)*y j

theorem arc_unique (f α : Rat) (x y : Nat → Rat) (hx : Arc f α x)
    (hy : Arc f α y) : x = y := by
  have eq (j : Nat) : x j = y j ∧ x (j+1) = y (j+1) := by
    induction j with
    | zero => exact ⟨hx.1.trans hy.1.symm, hx.2.1.trans hy.2.1.symm⟩
    | succ j ih =>
      have nonneg : 0 ≤ (j : Rat) := Rat.natCast_nonneg
      refine ⟨ih.2, cancel ((j:Rat)+2) _ _ (by grind) ?_⟩
      rw [hx.2.2, hy.2.2, ih.1, ih.2]
  exact funext (fun j => (eq j).1)

/-- The offset in each of the three T polynomials is nonnegative.
    A term indexed above N+2 cannot contribute, even at rank two. -/
theorem window (k a c d p i n N : Int) (hk : k ≤ 2) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 ≤ p) (hn : n ≤ N)
    (index : 2*i = a+c-3*k-1+d+2*(d%2)+p+k+5) :
    0 ≤ i ∧ (N+2 < i → 2*n < k+1+(2*i-k-5)) := by omega

theorem residue_index (k n i : Int) :
    (2*n-k)-1-(2*i-k-5) = 2*(n+2-i) := by omega

/-- The coefficient of z^m in (1-z)·2z S'_q, with z=T²,
    equals that of (2z+q(1-z)) S_q - q S_(q+1) by differentiation.
    The preceding coefficient prev is zero for m=0. -/
theorem derivative_step (q m current prev next : Rat)
    (eq : 2*m*current - 2*(m-1)*prev =
          2*prev + q*(current-prev) - q*next) :
    q*next = (q-2*m)*(current-prev) := by grind

/-- Absorb (q-1)! and the common denominator into each residue row. -/
theorem integer_step (q m current prev next scale : Rat)
    (eq : q*next = (q-2*m)*(current-prev)) :
    (q*scale)*next = (q-2*m)*(scale*current-scale*prev) := by
  have := congrArg (fun x => scale*x) eq
  grind

end Independent.Moments
