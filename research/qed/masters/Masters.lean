import Std

/-! Algebraic kernel for the Euclidean vacuum family. All analytic premises
are parameters. No identification of d with the integer 4 is made. -/
set_option autoImplicit false
namespace Masters
open Lean.Grind
attribute [local instance] Ring.intCast

variable {K : Type} [Field K]

/-- Family in the fixed order A B C H U V. -/
abbrev Family (R : Type) := Int → Int → Int → Int → Int → Int → R

/-- Two generating transformations on signed indices. -/
def flip (I : Family K) : Family K := fun a b c h u v => I b a h c u v
def swap (I : Family K) : Family K := fun a b c h u v => I a c b h v u

omit [Field K] in
theorem flip_involution (I : Family K) : flip (flip I) = I := rfl
omit [Field K] in
theorem swap_involution (I : Family K) : swap (swap I) = I := rfl

/-- Reflection of p and q changes the sign of q·r.
The linear combination includes H even if the H propagator is absent. -/
def twiceQR (I : Family K) : Family K := fun a b c h u v =>
  I (a-1) b c h u v + I a b c (h-1) u v -
  I a (b-1) c h u v - I a b (c-1) h u v

theorem numerator_flip (I : Family K) (a b c h u v : Int) :
    twiceQR (flip I) a b c h u v = -flip (twiceQR I) a b c h u v := by
  unfold twiceQR flip
  grind

/-- The action really is pullback of all six signed powers. -/
def integrand (A B C H U V : K) : Family K := fun a b c h u v =>
  A ^ (-a) * B ^ (-b) * C ^ (-c) * H ^ (-h) * U ^ (-u) * V ^ (-v)

theorem signed_transport (A B C H U V : K) :
    flip (integrand A B C H U V) = integrand B A H C U V ∧
    swap (integrand A B C H U V) = integrand A C B H V U := by
  constructor <;> funext a b c h u v <;> unfold integrand <;>
    first | unfold flip; grind | unfold swap; grind

/-- Momentum-space divergence equations. Their use requires the absence
of surface terms after regularisation and continuation. -/
structure IBP (d : K) (I : Family K) : Prop where
  scaleQ : ∀ a b c h u v : Int,
    0 = (d - 2*↑u - ↑b - ↑h) * I a b c h u v
      + ↑b * (I (a-1) (b+1) c h u v - I a (b+1) c h (u-1) v)
      + ↑h * (I a b (c-1) (h+1) u v - I a b c (h+1) (u-1) v)
  shearR : ∀ a b c h u v : Int,
    0 = ↑b * (I a (b+1) c (h-1) u v - I a b c h u v - I a (b+1) c h u (v-1))
      + ↑h * (I a b c h u v - I a (b-1) c (h+1) u v + I a b c (h+1) u (v-1))
      + ↑u * twiceQR I a b c h (u+1) v
  shearP : ∀ u v : Int,
    0 = (1 - (u : K)) * I 1 1 1 0 u v
      + I 0 2 1 0 u v - I 1 2 1 0 (u-1) v - 2*I 1 2 1 0 u v
      + ↑u * (I 1 0 1 0 (u+1) v - I 0 1 1 0 (u+1) v)
  scaleX : ∀ a h u v : Int,
    0 = (d - 2*↑a - ↑u - ↑v) * I a 1 1 h u v + 2*↑a * I (a+1) 1 1 h u v
      + ↑h * (I a 0 1 (h+1) u v + I a 1 0 (h+1) u v
        - I a 1 1 (h+1) (u-1) v - I a 1 1 (h+1) u (v-1) - 2*I a 1 1 (h+1) u v)
      + ↑u * (I a 0 1 h (u+1) v - I (a-1) 1 1 h (u+1) v)
      + ↑v * (I a 1 0 h u (v+1) - I (a-1) 1 1 h u (v+1))
  dilation : ∀ u v : Int,
    0 = (3*d - 8 - 2*↑u - 2*↑v) * I 1 1 1 1 u v
      + 2 * (I 2 1 1 1 u v + I 1 2 1 1 u v + I 1 1 2 1 u v + I 1 1 1 2 u v)

/-- Analytic change-of-variable and scaleless premises. -/
structure Routing (I : Family K) : Prop where
  reflectQ : ∀ a b c h u v, I a b c h u v = I b a h c u v
  reflectR : ∀ a b c h u v, I a b c h u v = I c h a b u v
  noQ : ∀ a c h u v, h ≤ 0 → I a 0 c h u v = 0
  noR : ∀ a b h u v, h ≤ 0 → I a b 0 h u v = 0

variable {d : K} {I : Family K}

/-- Allow inversion only at a non-vanishing pivot. -/
theorem solvePivot {pivot x rhs : K} (nz : pivot ≠ 0) (eq : pivot*x = rhs) :
    x = rhs / pivot := by
  rw [← eq, Field.div_eq_mul_inv, CommRing.mul_comm pivot,
      Semiring.mul_assoc, Field.mul_inv_cancel nz, Semiring.mul_one]

/-- Eliminate a second dotted integral by combining the q and r vector
fields at two distinct photon seeds. The right side has lower mass sum. -/
theorem crossedDot (ibp : IBP d I) (a b c h u v : Int) :
    2*(b : K)*I a (b+1) c h u v =
      (d - 2*↑u - 2 - ↑b - ↑h) * I a b c h (u+1) v
      + ↑b * I (a-1) (b+1) c h (u+1) v + ↑h * I a b (c-1) (h+1) (u+1) v
      + ↑b * I a (b+1) c (h-1) u (v+1) + (↑h - ↑b) * I a b c h u (v+1)
      - ↑h * I a (b-1) c (h+1) u (v+1)
      + ↑u * twiceQR I a b c h (u+1) (v+1) := by
  have s := ibp.scaleQ a b c h (u+1) v
  have r := ibp.shearR a b c h u (v+1)
  simp only [Int.add_sub_cancel, Ring.intCast_add, Ring.intCast_one] at s r
  grind

/-- The q Euler equation alone suffices when H is absent or polynomial. -/
theorem adjacentSide (ibp : IBP d I) (a b c h u v : Int) :
    (b : K)*I a (b+1) c h u v =
      (d - 2*↑u - 2 - ↑b - ↑h) * I a b c h (u+1) v
      + ↑b * I (a-1) (b+1) c h (u+1) v
      + ↑h * (I a b (c-1) (h+1) (u+1) v - I a b c (h+1) u v) := by
  have s := ibp.scaleQ a b c h (u+1) v
  simp only [Int.add_sub_cancel, Ring.intCast_add, Ring.intCast_one] at s
  grind

/-- At fixed y=p+q, z=p+r, the x=p dilation removes a central dot. -/
theorem adjacentCentre (ibp : IBP d I) (route : Routing I)
    (a h u v : Int) (hh : h ≤ 0) :
    2*(a : K)*I (a+1) 1 1 h u v =
      (2*↑a + ↑u + ↑v - d)*I a 1 1 h u v
      + ↑h * (I a 1 1 (h+1) (u-1) v + I a 1 1 (h+1) u (v-1)
        + 2*I a 1 1 (h+1) u v)
      + ↑u * I (a-1) 1 1 h (u+1) v + ↑v * I (a-1) 1 1 h u (v+1) := by
  have s := ibp.scaleX a h u v
  rw [route.noQ _ _ _ _ _ hh, route.noR _ _ _ _ _ hh] at s
  by_cases hz : h = 0
  · subst h
    simp only [Ring.intCast_zero] at s ⊢
    grind
  · have hh' : h+1 ≤ 0 := by omega
    rw [route.noQ _ _ _ _ _ hh', route.noR _ _ _ _ _ hh'] at s
    grind

/-- Remove one factor of the missing fourth electron line. This equation
includes the two opposite-corner terms that survive the pinches. -/
theorem adjacentNumerator (ibp : IBP d I) (route : Routing I)
    (h u v : Int) (hh : h < 0) :
    (d - ↑u - 2 - ↑h)*I 1 1 1 h u v =
      I 1 2 1 (h+1) (u-1) (v-1) - I 0 2 1 h u v
      - (↑h + 1)*I 1 1 1 (h+2) (u-1) (v-1)
      - (↑u - 1)*I 0 1 1 (h+1) u v := by
  have s := ibp.scaleQ 1 1 1 h u v
  have r := ibp.shearR 1 1 1 (h+1) (u-1) v
  simp only [twiceQR, Int.add_sub_cancel, Int.sub_add_cancel, Ring.intCast_add,
    Ring.intCast_sub, Ring.intCast_one, show (1:Int)+1 = 2 from rfl,
    show (1:Int)-1 = 0 from rfl, show h+1+1 = h+2 by omega] at s r
  have hh' : h+1 ≤ 0 := by omega
  rw [route.noR _ _ _ _ _ hh'] at s
  rw [route.noQ 1 1 (h+1) u v hh', route.noR 1 1 (h+1) u v hh'] at r
  by_cases hz : h+1 = 0
  · have zero : (h : K) + 1 = 0 := by
      rw [← Ring.intCast_one, ← Ring.intCast_add, hz, Ring.intCast_zero]
    rw [zero] at r ⊢
    grind
  · rw [route.noQ 1 1 (h+2) (u-1) v (by omega)] at r
    grind

/-- The adjacent five-line seed obeys a first-order recurrence, valid
in either direction when the corresponding pivot is nonzero. -/
theorem adjacentPhoton (ibp : IBP d I) (route : Routing I) (w v : Int) :
    2*(d-2*↑w-1)*I 1 1 1 0 w v =
      (1+↑w-d)*I 1 1 1 0 (w-1) v - (↑w-1)*I 0 1 1 0 w v - 2*I 0 2 1 0 w v := by
  have s := ibp.scaleQ 1 1 1 0 w v
  have t := ibp.scaleQ 1 1 1 0 (w-1) v
  have p := ibp.shearP (w-1) v
  simp only [Int.sub_add_cancel, Ring.intCast_sub, Ring.intCast_one,
    Ring.intCast_zero, show (1:Int)+1 = 2 from rfl, show (1:Int)-1 = 0 from rfl] at s t p
  rw [route.noQ _ _ _ _ _ (by decide)] at p
  grind

/-- Dilation and reflections eliminate all four dots in the crossed seed. -/
theorem crossedPhoton (ibp : IBP d I) (route : Routing I) (w v : Int) :
    4*(d-2*↑w-2)*I 1 1 1 1 w v =
      (6+2*↑w+2*↑v-3*d)*I 1 1 1 1 (w-1) v - 8*I 0 2 1 1 w v := by
  have s := ibp.scaleQ 1 1 1 1 w v
  have t := ibp.dilation (w-1) v
  simp only [Ring.intCast_sub, Ring.intCast_one, show (1:Int)+1 = 2 from rfl,
    show (1:Int)-1 = 0 from rfl] at s t
  rw [route.reflectR 1 1 0 2, route.reflectR 1 1 1 2] at s
  rw [route.reflectQ 2 1 1 1, route.reflectR 1 1 2 1,
      route.reflectQ 2 1 1 1, route.reflectR 1 1 1 2] at t
  grind


/-- The Schwinger quadratic form has only sixteen independent triples. -/
def determinant (A B C H U V : K) : K :=
  let xx := A+B+C+H
  let xy := B+H
  let xz := C+H
  let yy := B+H+U
  let yz := H
  let zz := C+H+V
  xx*(yy*zz-yz*yz) - xy*(xy*zz-yz*xz) + xz*(xy*yz-yy*xz)

theorem determinant_support (A B C H U V : K) :
    determinant A B C H U V =
      A*B*C + A*B*H + A*B*V + A*C*H + A*C*U + A*H*U + A*H*V + A*U*V +
      B*C*H + B*C*U + B*C*V + B*H*U + B*U*V + C*H*V + C*U*V + H*U*V := by
  unfold determinant
  grind

/-- Exact increment, hence the derivative for a missing A. -/
theorem insertA (A B C H U V t : K) :
    determinant (A+t) B C H U V - determinant A B C H U V =
      t*(B*C + B*H + B*V + C*H + C*U + H*U + H*V + U*V) := by
  rw [determinant_support, determinant_support]
  grind

theorem insertH (A B C H U V t : K) :
    determinant A B C (H+t) U V - determinant A B C H U V =
      t*(A*B + A*C + A*U + A*V + B*C + B*U + C*V + U*V) := by
  rw [determinant_support, determinant_support]
  grind

/-- The signed photon recursion cannot move away from zero. -/
theorem photon_decreases (u v : Int) (ne : u ≠ 0) :
    (if u > 0 then u-1 else u+1).natAbs + v.natAbs < u.natAbs + v.natAbs := by
  split <;> omega

/- An orbit representative need not be unique. For any symmetry-closed
family, changing representatives leaves the sum of all weights unchanged. -/
variable {α : Type}

def weighted (f : α → K) : List (K × α) → K
  | [] => 0
  | (c,i)::xs => c*f i + weighted f xs

theorem weighted_congr (f g : α → K) (xs : List (K × α))
    (eq : ∀ t ∈ xs, f t.2 = g t.2) : weighted f xs = weighted g xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨c,i⟩ := head
    have e : f i = g i := eq (c,i) (by simp)
    simp only [weighted, e, ih (fun t ht => eq t (by simp [ht]))]

theorem weighted_transport (f : α → K) (rep : α → α) (xs : List (K × α))
    (pres : ∀ i, f (rep i) = f i) :
    weighted f (xs.map (fun x => (x.1, rep x.2))) = weighted f xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨c,i⟩ := head
    simp only [List.map, weighted, pres, ih]

/-- A certificate row stores an equation before division. -/
structure Row (A R : Type) where
  target : A
  pivot : R
  children : List (R × A)

def holds (f : α → K) (r : Row α K) : Prop :=
  r.pivot * f r.target = weighted f r.children

/-- Every RHS must be known before checking a pivot. Repeated indices
are legal and no dropping of coefficients is implicit. -/
def replay (tab : α → K) (goal : List (K × α)) (known : List α) :
    List (Row α K) → Prop
  | [] => ∀ t ∈ goal, t.2 ∈ known
  | r :: rs => r.pivot ≠ 0 ∧ (∀ t ∈ r.children, t.2 ∈ known) ∧ holds tab r ∧
      replay tab goal (r.target :: known) rs

/-- Sound over any field, in particular dimension-dependent coefficients.
The independent obligations are validity of the row equations and masters.
A zero pivot or a missing dependency cannot discharge the premises. -/
theorem replay_sound (f tab : α → K) (goal : List (K × α))
    (known : List α) (rows : List (Row α K))
    (base : ∀ i ∈ known, f i = tab i)
    (valid : ∀ r ∈ rows, holds f r)
    (accepted : replay tab goal known rows) :
    weighted f goal = weighted tab goal := by
  induction rows generalizing known with
  | nil =>
    apply weighted_congr
    exact fun t ht => base t.2 (accepted t ht)
  | cons r rs ih =>
    obtain ⟨nz, ready, checked, rest⟩ := accepted
    have h := valid r (by simp)
    have agree := weighted_congr f tab r.children (fun t ht => base _ (ready t ht))
    have step : f r.target = tab r.target := by
      rw [solvePivot nz h, solvePivot nz checked, agree]
    apply ih (r.target::known) _ (fun s hs => valid s (by simp [hs])) rest
    intro i hi
    rcases List.mem_cons.mp hi with eq | old
    · exact eq.symm ▸ step
    · exact base i old

end Masters
