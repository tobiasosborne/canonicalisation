import Std

/-! Rotational tensor projection by partial traces of delta matchings.
All coefficient identities precede d = 4 - 2ε. -/
set_option autoImplicit false
namespace Labelled

section Pairs
variable {α : Type} [DecidableEq α]

/-- Delete the traced slots a and b. Store the residual matching with
a,b fixed, joining their former partners. -/
def cut (p : α → α) (a b x : α) : α :=
  if x = a ∨ x = b then x else
  if p x = a then p b else if p x = b then p a else p x

/-- Attach the two slots to a directed residual edge (u,v). -/
def join (q : α → α) (a b u v x : α) : α :=
  if x = a then u else if x = b then v else
  if x = u then a else if x = v then b else q x

/-- A matching with no loop on the traced slots has exactly one
reconnection witness. -/
theorem remove_edge (p : α → α) (a b : α) (ab : a ≠ b)
    (inv : ∀ i, p (p i) = i) (free : ∀ i, p i ≠ i) (diff : p a ≠ b) :
    cut p a b (p a) = p b ∧ cut p a b (p b) = p a ∧
    join (cut p a b) a b (p a) (p b) = p := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cut, free a, diff, inv]
  · have ba : p b ≠ a := by grind
    simp [cut, free b, ba, inv, Ne.symm ab]
  · funext i
    unfold join cut
    grind

theorem restore_edge (q : α → α) (a b u v : α) (ab : a ≠ b)
    (ua : u ≠ a) (ub : u ≠ b) (va : v ≠ a) (vb : v ≠ b) (uv : u ≠ v)
    (qa : q a = a) (qb : q b = b) (edge : q u = v) (inv : ∀ x, q (q x) = x) :
    let p := join q a b u v
    (∀ i, p (p i) = i) ∧ cut p a b = q ∧ p a = u ∧ p b = v := by
  dsimp only
  have vu : q v = u := by rw [← edge, inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold join
    grind
  · funext i
    unfold cut join
    grind
  · simp [join]
  · simp [join, Ne.symm ab]

theorem remove_loop (p : α → α) (a b : α)
    (inv : ∀ i, p (p i) = i) (loop : p a = b) :
    ∀ x, x ≠ a → x ≠ b → cut p a b x = p x := by
  intro x xa xb
  unfold cut
  grind

end Pairs

section Scalar
variable {K : Type} [Lean.Grind.CommRing K]

/-- After clearing denominators the angular matrix is d I + C.
Compare the coefficients of degree n+1 downwards. This works for
any fixed C and an entire vector of coefficient polynomials. -/
theorem trace_unique {V : Type} (x y : Nat → V) (C : V → V) (sub : V → V → V)
    (rhs : Nat → V) (eqX : ∀ n, x n = sub (rhs (n+1)) (C (x (n+1))))
    (eqY : ∀ n, y n = sub (rhs (n+1)) (C (y (n+1))))
    (N : Nat) (bounded : ∀ n ≥ N, x n = y n) : x = y := by
  funext n
  suffices h : ∀ m n, N ≤ n+m → x n = y n from h N n (by omega)
  intro m
  induction m with
  | zero => intro n hn; exact bounded n hn
  | succ m ih =>
    intro i hi
    rw [eqX i, eqY i, ih (i+1) (by omega)]

/-- One step of eliminating a nonzero pivot, applied to residuals. -/
theorem eliminate (pivot inv p q c : K) (unit : pivot * inv = 1) :
    (p = 0 ∧ q = 0) ↔ (inv*p = 0 ∧ q-c*(inv*p) = 0) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    grind
  · rintro ⟨h,g⟩
    have e : p = pivot*(inv*p) := by grind
    grind

/-- Shifted dot, allowing the two momenta to carry a common mass axis. -/
theorem shift_dot (base pk pl qk ql a b c e x y : K) :
    base + a*x*qk + b*y*ql + c*x*pk + e*y*pl + a*x*e*y + b*y*c*x =
      base + x*(c*pk+a*qk) + y*(e*pl+b*ql) + x*y*(a*e+b*c) := by grind

/-- In the quotient x³ = y³ = 0 the reciprocal is a finite polynomial. -/
theorem reciprocal (x y a b D inv : K) (hx : x^3 = 0) (hy : y^3 = 0)
    (unit : D*inv = 1) :
    let u := -(x*a+y*b)*inv
    (D+x*a+y*b)*inv*(1+u+u^2+u^3+u^4) = 1 := by
  dsimp only
  have nil : (x*a+y*b)^5 = 0 := by
    calc
      _ = x^3*(x^2*a^5 + 5*x*a^4*y*b + 10*a^3*y^2*b^2)
        + y^3*(10*x^2*a^2*b^3 + 5*x*a*y*b^4 + y^2*b^5) := by grind
      _ = _ := by rw [hx, hy]; grind
  have geom (u : K) : (1-u)*(1+u+u^2+u^3+u^4) = 1-u^5 := by grind
  rw [show (D+x*a+y*b)*inv = 1-(-(x*a+y*b)*inv) by grind, geom,
      show ((-(x*a+y*b)*inv)^5 : K) = -((x*a+y*b)^5 * inv^5) by grind, nil]
  grind

/-- Opposite and adjacent corners of the square of momenta.
A,B,C,H include the unit mass squared. -/
theorem scalar_dots (p q r pq pr qr : K) :
    let A := 1+p
    let B := A+2*pq+q
    let C := A+2*pr+r
    let H := B+2*pr+2*qr+r
    2*(1+p+pq) = A+B-q ∧ 2*(1+p+pr) = A+C-r ∧
    2*(1+p+pq+pr) = B+C-q-r ∧ 2*(1+p+pq+pr+qr) = A+H-q-r ∧
    2*(1+p+2*pq+q+pr+qr) = B+H-r ∧ 2*(1+p+2*pr+r+pq+qr) = C+H-q := by
  dsimp only
  grind

/-- Lower sunset after clearing all gamma and factorial denominators.
t is (3-h)_(a-3), r = (a-h)_u, s = (3-h)_(b+u-3),
q = (h)_(-u), w = (a+b+u-2h)_u. -/
theorem sunset (h hu gu au bu g gw t r s q w A B : K)
    (photon : hu = h*q) (massA : au = g*t*r) (massB : bu = g*s)
    (both : gw = gu*w) :
    (hu*gu*au*bu)*(A*B*w) = (h*A*B*gw*g*g)*(t*r*s*q) := by
  rw [photon, massA, massB, both]
  grind

/-- A rising factorial is fixed for positive and negative integer shifts
by the two directional gamma recurrences. -/
theorem gamma_shifts (g v : Int → K) (base : v 0 = 1)
    (factor : Int → K)
    (stepG : ∀ i, g (i+1) = g i * factor i)
    (stepV : ∀ i, v (i+1) = v i * factor i)
    (cancel : ∀ i a b, a * factor i = b * factor i → a = b) :
    ∀ i, g i = g 0 * v i := by
  have pos (n : Nat) : g (↑n) = g 0 * v (↑n) := by
    induction n with
    | zero => simp [base, Lean.Grind.Semiring.mul_one]
    | succ n ih =>
      rw [Int.natCast_succ, stepG, stepV, ih]
      grind
  have neg (n : Nat) : g (-↑n) = g 0 * v (-↑n) := by
    induction n with
    | zero => simp [base, Lean.Grind.Semiring.mul_one]
    | succ n ih =>
      rw [show -(↑(n+1) : Int) = -↑n-1 by omega]
      apply cancel (-↑n-1)
      rw [← stepG]
      rw [Lean.Grind.Semiring.mul_assoc, ← stepV, Int.sub_add_cancel, ih]
  intro i
  cases i with
  | ofNat n => exact pos n
  | negSucc n => exact neg (n+1)

/-- The non-forward Taylor jet is univariate. The quadratic shift
contains the norm of the entire prefix and can be nonzero. -/
theorem normal_reciprocal (t a b D inv : K) (nil : t^5 = 0) (unit : D*inv = 1) :
    let u := -(t*a+t^2*b)*inv
    (D+t*a+t^2*b)*inv*(1+u+u^2+u^3+u^4) = 1 := by
  dsimp only
  have geom (u : K) : (1-u)*(1+u+u^2+u^3+u^4) = 1-u^5 := by grind
  have fifth : (-(t*a+t^2*b)*inv)^5 = t^5*(-(a+t*b)*inv)^5 := by grind
  rw [show (D+t*a+t^2*b)*inv = 1-(-(t*a+t^2*b)*inv) by grind, geom, fifth, nil]
  grind

/-- At four shift slots, invariant decomposition orthogonal to the
polarisation has three coefficients. Two orthogonal unit probes
isolate them, even if the actual shifts are not mutually orthogonal. -/
theorem normal_axes {V : Type} (dot : V → V → K) (T : V → V → V → V → K)
    (a b c : K) (invariant : ∀ i j k l,
      T i j k l = a*dot i j*dot k l + b*dot i k*dot j l + c*dot i l*dot j k)
    (u v : V) (uu : dot u u = 1) (vv : dot v v = 1)
    (uv : dot u v = 0) (vu : dot v u = 0) (i j k l : V) :
    T i j k l = T u u v v*dot i j*dot k l + T u v u v*dot i k*dot j l +
      T u v v u*dot i l*dot j k := by
  rw [invariant, invariant u u, invariant u v u, invariant u v v, uu, vv, uv, vu]
  grind

theorem normal_axis {V : Type} (dot T : V → V → K)
    (a : K) (invariant : ∀ i j, T i j = a*dot i j)
    (u : V) (uu : dot u u = 1) (i j : V) :
    T i j = T u u * dot i j := by rw [invariant, invariant u u, uu]; grind

end Scalar
end Labelled
