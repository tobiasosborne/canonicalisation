import Std

/-! The four physical Clifford matrices, the alternative rooted matrix,
    the small-set census and the effects of deleting a parent trace. -/
set_option autoImplicit false
namespace Independent.Trace

-- A monomial matrix is specified on basis states by a permutation
-- and a power of i. On two qubits the earlier-bit parity is s % 2.
def step (μ s : Nat) : Nat × Nat :=
  let j := μ/2
  (s ^^^ (1 <<< j), (if j = 0 then 0 else 2*(s%2)) + (μ%2)*(1+2*((s >>> j)%2)))

def pair (μ ν s : Nat) : Nat × Nat :=
  let right := step ν s
  let left := step μ right.1
  (left.1, (left.2+right.2)%4)

theorem clifford : ∀ μ ν s : Fin 4,
    let a := pair μ ν s
    let b := pair ν μ s
    (μ = ν → a = (s.val, 0)) ∧
    (μ ≠ ν → a.1 = b.1 ∧ a.2 = (b.2+2)%4) := by decide +kernel

theorem spin : ∀ j : Fin 2, ∀ s : Fin 4,
    let a := pair (2*j.val) (2*j.val+1) s
    a.1 = s.val ∧ (a.2+1)%4 = (if (s.val >>> j.val)%2 = 0 then 2 else 0) := by
  decide +kernel

structure Vec where
  x : Rat
  y : Rat
  z : Rat

structure Mat where
  r : Vec
  s : Vec
  t : Vec

def dot (u v : Vec) : Rat := u.x*v.x+u.y*v.y+u.z*v.z

def cross (u v : Vec) : Vec :=
  ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩

def form (a b c t u v q : Rat) : Mat :=
  ⟨⟨a+b+v, -b-q, -v⟩, ⟨-b+q, b+c+u, -c-q⟩, ⟨-v, -c+q, c+t+v⟩⟩

def det (M : Mat) : Rat := dot M.r (cross M.s M.t)

def marked (M : Mat) (x y : Vec) : Rat :=
  y.x * dot x (cross M.s M.t) + y.y * dot x (cross M.t M.r) +
    y.z * dot x (cross M.r M.s)

def edge : Nat → Vec
  | 0 => ⟨-1, 0, 0⟩
  | 1 => ⟨1, -1, 0⟩
  | 2 => ⟨0, 1, -1⟩
  | _ => ⟨0, 0, 1⟩

/-- At fixed endpoints, evaluation on the four corners recovers all
    photon powers of a multiaffine cofactor. -/
theorem corners (a b c d : Rat) :
    let f := fun x y => a+b*x+c*y+d*x*y
    f 0 0 = a ∧ f 1 0 - f 0 0 = b ∧ f 0 1 - f 0 0 = c ∧
    f 1 1 - f 1 0 - f 0 1 + f 0 0 = d := by grind

abbrev Support := List (Nat × Nat)

def bits (m : Nat) : Int :=
  ↑((m &&& 1) + (m/2 &&& 1) + (m/4 &&& 1) + (m/8 &&& 1) +
    (m/16 &&& 1) + (m/32 &&& 1))

def val (f : Nat) (s : Support) : Int :=
  s.foldl (fun low term => min low (bits (f &&& term.1) -
    (if f &&& 15 == 15 then (term.2 : Int) else 0))) 7

def margins (U A B C D X Y : Support) (f : Nat) : List Int :=
  let u := val f U
  let a := val f A
  let b := val f B
  let c := val f C
  let d := val f D
  let x := val f X
  let y := val f Y
  let k := bits f + (if f &&& 15 == 15 then 4 else 0)
  [k-2*u, k+a-3*u, k+b-3*u, k+c-3*u, k+d-3*u, k+x-3*u, k+y-3*u,
   k+a+c-4*u, k+b+d-4*u, k+x+y-4*u]

def census (U A B C D X Y : Support) (f : Nat) : Bool :=
  let row := margins U A B C D X Y f
  val f U == val f (U.filter (fun t => t.2 == 0)) &&
    row.all (fun m => decide (0 ≤ m)) &&
    (row.contains 0 == [19,38,28,41,62,61,59,55].contains f)

/-- Ordered triples with three distinct indices give a minus sign.
    A distinguished long index changes sign with even multiplicity. -/
theorem crossing (d : Rat) :
    let signed := d^3-2*d*(d-1)*(d-2)
    let odd := 1+3*(d-1)*(3-d)
    signed = -d*(d^2-6*d+4) ∧ -signed+2*odd = (d-2)*(d^2-10*d+8) := by grind

theorem long_trace (z s d : Rat) (hyp : z^2 - s^2 = 1) :
    (4*z*(4*z^2) - 2*s*(8*z*s))/4 = 4*z ∧
    (d-4)*4*z^2/4 = (d-4)*(1+(2*z^2-1))/2 := by
  have := congrArg (fun x => z*x) hyp
  grind

/-- The factor on the long slash is p₁, before integration. -/
theorem long_factor (n e : Rat) :
    4*(1-n) + ((4-2*e)-4) = -2*(2*n-2+e) := by grind

/-- The 02|13 term is invisible to the uniform-fraction mean, even
    though on one interior ray (a,c)=(A/4,C/4) it is nonzero. -/
theorem crossed_deletion (A C : Rat) (ha : A ≠ 0) (hc : C ≠ 0) :
    let R := fun a c => a*c-(A-a)*(C-c)
    R (A/2) (C/2) = 0 ∧ R (A/4) (C/4) ≠ 0 := by
  dsimp only
  have nz : A*C ≠ 0 := by rw [Ne, Rat.mul_eq_zero]; grind
  grind

/-- Omitting d−4 in the parent and both nested restorations multiplies
    the common slash factor m³/(2h) by j/(j+e). Clear the denominator
    of e² ΔX/4^n before any Laurent expansion. -/
theorem spectator_change (j e m h U factor ratio : Rat)
    (hf : 2*h*factor = m^3) (hr : (j+e)*ratio = j) :
    h * (4*(2*(j+e)*U)*factor*(1-ratio)) = 4*m^3*e*U := by
  have := congrArg (fun x => 4*m^3*U*x) hr
  have := congrArg (fun x => 4*(j+e)*U*(1-ratio)*x) hf
  grind

theorem spectator_jet (u₀ u₁ x y : Rat)
    (pole : 2*x = 4*8*u₀) (finite : 2*y-x = 4*(8*u₁-24*u₀)) :
    x = 16*u₀ ∧ y = 16*u₁-40*u₀ := by grind

example : (16 * (16 * (1/240)) : Rat) = 16/15 ∧
    (16 * (16 * (1/240) - 40 * (1/240)) : Rat) = -8/5 := by decide +kernel

end Independent.Trace
