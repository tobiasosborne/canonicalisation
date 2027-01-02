import Std

/-! Finite UV census for the six edges of ABAB.
    An entry is 1 on a shrinking edge, 0 otherwise.
    The monomial supports of the heat-kernel minors are inputs. -/
set_option autoImplicit false
namespace Exchange.Faces

def cubic (a b c d : Nat) := min (a+b+min c d) (c+d+min a b)

def tree (a b c d u v : Nat) :=
  min (min (u+v+min (min a b) (min c d)) (v+min a b+min c d))
      (min (u+min a d+min b c) (cubic a b c d))

/-- Adjacent slash endpoints with complementary electron orders r,s.
    The closing photon has order u. -/
def adjacent (r s u v : Nat) :=
  min (min (u+v) (v+min r s)) (r+s)

def opposite (r s u v : Nat) := min (u+v) (r+s)

/-- Explicit phase terms of either kind of minor are supported on
    u v times at least one of the complementary electron times. -/
def phase (r s u v : Nat) := u+v+min r s

theorem domination (r s u v : Nat) :
    adjacent r s u v ≤ phase r s u v ∧ opposite r s u v ≤ phase r s u v := by
  unfold adjacent opposite phase
  omega

/-- Left and right sides of the sector inequality. At equality the face
    must belong to the allowed list and every marked phase term must
    improve its exponent. -/
def allowed (lhs rhs : Nat) (face improved : Bool) : Bool :=
  decide (lhs ≤ rhs) && (lhs != rhs || (face && improved))

theorem allowed_iff (lhs rhs : Nat) (face improved : Bool) :
    allowed lhs rhs face improved = true ↔
      lhs ≤ rhs ∧ (lhs = rhs → face = true ∧ improved = true) := by
  by_cases h : lhs = rhs <;> simp [allowed,h]

def census (a b c d u v : Nat) : Bool :=
  let electrons := a+b+c+d
  let size := electrons+u+v
  let m := size + (if electrons == 4 then 4 else 0)
  let t := tree a b c d u v
  let pentad := size == 5 && electrons == 3
  let t01 := size == 3 && a+b+u == 3
  let t23 := size == 3 && c+d+u == 3
  let t12 := size == 3 && b+c+v == 3
  let t30 := size == 3 && d+a+v == 3
  let marginal := pentad || t01 || t23 || t12 || t30
  let w := adjacent c d u v
  let z := adjacent a b u v
  let l := adjacent d a v u
  let r := adjacent b c v u
  let g := opposite b d u v
  let h := opposite a c u v
  let iw := decide (w < phase c d u v)
  let iz := decide (z < phase a b u v)
  let il := decide (l < phase d a v u)
  let ir := decide (r < phase b c v u)
  let ig := decide (g < phase b d u v)
  let ih := decide (h < phase a c u v)
  size == 0 ||
    (allowed (2*t) m false false &&
     allowed (3*t) (m+w) (pentad || t01) iw &&
     allowed (3*t) (m+z) (pentad || t23) iz &&
     allowed (3*t) (m+l) (pentad || t12) il &&
     allowed (3*t) (m+r) (pentad || t30) ir &&
     allowed (3*t) (m+g) pentad ig &&
     allowed (3*t) (m+h) pentad ih &&
     allowed (4*t) (m+w+z) (pentad || t01 || t23) (iw && iz) &&
     allowed (4*t) (m+l+r) (pentad || t12 || t30) (il && ir) &&
     allowed (4*t) (m+g+h) pentad (ig && ih) &&
     (!marginal ||
       (decide (t < u+v+min (a+c) (b+d)) &&
        decide (t < u+v+cubic a b c d))) &&
     (!pentad ||
       (t == 2 && w+a+b == 3 && z+c+d == 3 &&
        l+b+c == 3 && r+a+d == 3 && g+a+c == 3 && h+b+d == 3)))

set_option maxHeartbeats 1500000 in
/-- All 63 nonempty shrinking sets, with all ten slash matchings.
    At a pentad the last tests distinguish a minor meeting the long
    electron (two short factors) from an internal one (one short factor).
    The strict marginal tests are for E/D and C/D, respectively. -/
theorem all_faces (a b c d u v : Bool) :
    census a.toNat b.toNat c.toNat d.toNat u.toNat v.toNat = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> decide

end Exchange.Faces
