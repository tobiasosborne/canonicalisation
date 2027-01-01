import Indices

/-! The two-mass sector. The checker reduces every Gamma shift to
integer polynomials, including shifts of the integration dimension. -/
set_option autoImplicit false
namespace Cert
open Lean.Grind
attribute [local instance] Ring.intCast

variable {K : Type} [Field K] {d : K} {J : Family K}

theorem cancel {x a b : K} (nz : x ≠ 0) (eq : x*a = x*b) : a = b :=
  (Masters.solvePivot nz eq).trans (Masters.solvePivot nz rfl).symm

/-- An argument a + t d/2 advances by l. All slopes used below are nonzero. -/
structure Shift where
  a : Int
  t : Int
  l : Int

def shifts (s b c u v : Int) : List Shift :=
  let w := u+v
  let k := b+c+2*w-4*s
  [⟨-1,1,s-u+1⟩, ⟨-1,1,s-v+1⟩, ⟨2,-1,w-2-s⟩, ⟨4,-3,b+c+w-4-3*s⟩,
   ⟨3,-2,b+w-3-2*s⟩, ⟨3,-2,c+w-3-2*s⟩, ⟨s,1,-s⟩, ⟨k,-4,6-k⟩]

def factorial : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat) * factorial n

def norm (b c u v : Int) : Int :=
  factorial (b-1).toNat * factorial (c-1).toNat *
  factorial (u-1).toNat * factorial (v-1).toNat

abbrev Gamma (K : Type) := Int → Int → K

/-- Γ(a+t d/2) is needed only for t ≠ 0. The unused t=0 slice
can be zero. The doubled equation avoids all division. -/
def Recurs (d : K) (G : Gamma K) := ∀ a t : Int,
  2 * G (a+1) t = (2 * ↑a + d * ↑t) * G a t

def startG (G : Gamma K) : List Shift → K
  | [] => 1
  | i :: is => G i.a i.t * startG G is

def endG (G : Gamma K) : List Shift → K
  | [] => 1
  | i :: is => G (i.a+i.l) i.t * endG G is

/-- Beta integrals, before any Gamma recursion. The last two entries
in shifts run from the new argument back to the reference argument. -/
def Beta (J : Family K) (G : Gamma K) := ∀ (s : Nat) (b c u v : Int),
  0 < b → 0 < c → 0 < u → 0 < v →
  let xs := shifts s b c u v
  startG G xs ≠ 0 ∧
  startG G xs * (↑(norm b c u v) * J s 0 b c 0 u v) = endG G xs * atNode J M

def rising (a t : Int) : Nat → P × P
  | 0 => ([1], [1])
  | n+1 =>
    let r := rising a t n
    (P.mul [2*(a+n), t] r.1, P.scale 2 r.2)

def ratio (i : Shift) : P × P :=
  if i.l < 0 then (rising (i.a+i.l) i.t (-i.l).toNat).swap
  else rising i.a i.t i.l.toNat

def product : List Shift → P × P
  | [] => ([1],[1])
  | i :: is =>
    let r := ratio i
    let x := product is
    (P.mul r.1 x.1, P.mul r.2 x.2)

def mixed (s : Nat) (b c u v : Int) : Eqn :=
  let r := product (shifts s b c u v)
  ⟨P.scale (norm b c u v) r.2, [(r.1,M)]⟩

variable {G : Gamma K}

theorem rising_valid (recurs : Recurs d G) (a t : Int) (n : Nat) :
    P.ev d (rising a t n).2 * G (a+n) t = P.ev d (rising a t n).1 * G a t := by
  induction n with
  | zero =>
    simp [rising]
  | succ n ih =>
    have eq := recurs (a+n) t
    rw [show a+↑(n+1) = a+↑n+1 by omega]
    simp only [rising, P.ev_scale, P.ev_mul, P.ev, Ring.intCast_mul]
    grind

theorem ratio_valid (recurs : Recurs d G) (i : Shift) :
    P.ev d (ratio i).2 * G (i.a+i.l) i.t = P.ev d (ratio i).1 * G i.a i.t := by
  unfold ratio
  split
  · have eq := rising_valid recurs (i.a+i.l) i.t (-i.l).toNat
    rw [show i.a+i.l+↑(-i.l).toNat = i.a by omega] at eq
    exact eq.symm
  · have eq := rising_valid recurs i.a i.t i.l.toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ i.l)] at eq
    exact eq

theorem product_valid (recurs : Recurs d G) (xs : List Shift) :
    P.ev d (product xs).2 * endG G xs = P.ev d (product xs).1 * startG G xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    have eq := ratio_valid recurs i
    simp only [product, P.ev_mul, endG, startG]
    grind

theorem mixed_valid (recurs : Recurs d G) (beta : Beta J G)
    (s : Nat) (b c u v : Int) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) :
    Valid d J ⟨s,0,b,c,0,u,v⟩ (mixed s b c u v) := by
  obtain ⟨nz, eq⟩ := beta s b c u v hb hc hu hv
  have prod := product_valid recurs (shifts s b c u v)
  simp only [Valid, mixed, linear, P.ev_scale, Semiring.add_zero]
  change ↑(norm b c u v) * _ * J s 0 b c 0 u v = _
  apply cancel nz
  grind

/-- One Schwinger insertion at A, with seed (a,b,c,h,u,v).
The eight pairs are precisely the support in Masters.insertA. -/
def insert (s : Nat) (a b c h u v : Int) : Eqn :=
  let f := fun (x : Int) => [2*s*x,x]
  ⟨[2], [
    ([2], ⟨s,a,b,c,h,u,v⟩),
    (f (b*c), ⟨s+1,a,b+1,c+1,h,u,v⟩),
    (f (b*h), ⟨s+1,a,b+1,c,h+1,u,v⟩),
    (f (b*v), ⟨s+1,a,b+1,c,h,u,v+1⟩),
    (f (c*h), ⟨s+1,a,b,c+1,h+1,u,v⟩),
    (f (c*u), ⟨s+1,a,b,c+1,h,u+1,v⟩),
    (f (h*u), ⟨s+1,a,b,c,h+1,u+1,v⟩),
    (f (h*v), ⟨s+1,a,b,c,h+1,u,v+1⟩),
    (f (u*v), ⟨s+1,a,b,c,h,u+1,v+1⟩)]⟩

def Schwinger (d : K) (J : Family K) :=
  ∀ (s : Nat) (a b c h u v : Int), a ≤ 0 → h ≤ 0 → 0 < b → 0 < c → 0 < u → 0 < v →
    2 * (J s (a-1) b c h u v - J s a b c h u v) =
    (d + 2 * ↑(s : Int)) * (
      ↑b * ↑c * J (s+1) a (b+1) (c+1) h u v +
      ↑b * ↑h * J (s+1) a (b+1) c (h+1) u v +
      ↑b * ↑v * J (s+1) a (b+1) c h u (v+1) +
      ↑c * ↑h * J (s+1) a b (c+1) (h+1) u v +
      ↑c * ↑u * J (s+1) a b (c+1) h (u+1) v +
      ↑h * ↑u * J (s+1) a b c (h+1) (u+1) v +
      ↑h * ↑v * J (s+1) a b c (h+1) u (v+1) +
      ↑u * ↑v * J (s+1) a b c h (u+1) (v+1))

theorem insert_valid (ins : Schwinger d J) (s : Nat) (a b c h u v : Int)
    (ha : a ≤ 0) (hh : h ≤ 0) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) :
    Valid d J ⟨s,a-1,b,c,h,u,v⟩ (insert s a b c h u v) := by
  have eq := ins s a b c h u v ha hh hb hc hu hv
  simp only [Valid, insert, linear, P.ev, atNode, Ring.intCast_mul,
    Semiring.mul_zero, Semiring.add_zero]
  grind

end Cert
