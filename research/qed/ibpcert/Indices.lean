import Polynomial

/-! Signed powers and exact rerouting. A positive shift s means dimension d+2s. -/
set_option autoImplicit false
namespace Cert
open Lean.Grind
attribute [local instance] Ring.intCast

structure Node where
  s : Nat
  a : Int
  b : Int
  c : Int
  h : Int
  u : Int
  v : Int
  deriving DecidableEq, Hashable, Repr, Inhabited

def T : Node := ⟨0,1,1,1,0,0,0⟩
def M : Node := ⟨0,0,1,1,0,1,1⟩
def N : Node := ⟨0,1,1,1,1,0,0⟩

def master (i : Node) := i == T || i == M || i == N

def mirror (i : Node) : Node := ⟨i.s,i.b,i.a,i.h,i.c,i.u,i.v⟩
def turn (i : Node) : Node := ⟨i.s,i.c,i.h,i.a,i.b,i.u,i.v⟩
def swap (i : Node) : Node := ⟨i.s,i.a,i.c,i.b,i.h,i.v,i.u⟩

/-- Prefer missing H then missing A. With two missing, put a
numerator at A. Otherwise put an available side dot at B. -/
def key (i : Node) : List Int :=
  [if i.h ≤ 0 then 1 else 0, if i.a ≤ 0 then 1-i.a else 0,
   i.b, i.u.natAbs, i.a, i.c, i.h, i.u, i.v]

def prefer (i j : Node) := if compare (key i) (key j) == .lt then j else i
def axes (i : Node) := prefer i (swap i)
def orient (i : Node) :=
  prefer (prefer (axes i) (axes (mirror i)))
         (prefer (axes (turn i)) (axes (mirror (turn i))))

variable {K : Type} [Field K]
abbrev Family (K : Type) := Nat → Masters.Family K

def atNode (J : Family K) (i : Node) : K := J i.s i.a i.b i.c i.h i.u i.v

/-- The extra assumptions beyond Masters.Routing include the photon
interchange, routing at shifted dimensions, and negative-power pinches. -/
structure Symmetry (J : Family K) : Prop where
  route : ∀ s, Masters.Routing (J s)
  exchange : ∀ s a b c h u v, J s a b c h u v = J s a c b h v u
  scaleless : ∀ s a b c h u v,
    ((a ≤ 0 ∨ h ≤ 0) ∧ (b ≤ 0 ∨ c ≤ 0)) ∨
    (a ≤ 0 ∧ h ≤ 0 ∧ (u ≤ 0 ∨ v ≤ 0)) → J s a b c h u v = 0

omit [Field K] in
theorem prefer_eq (f : Node → K) (i j : Node) (x : K)
    (hi : f i = x) (hj : f j = x) : f (prefer i j) = x := by
  unfold prefer
  split <;> assumption

theorem orient_eq {J : Family K} (sym : Symmetry J) (i : Node) :
    atNode J (orient i) = atNode J i := by
  have axesEq : ∀ n, atNode J (axes n) = atNode J n := fun n =>
    prefer_eq _ _ _ _ rfl (sym.exchange ..).symm
  have mq : ∀ n, atNode J (mirror n) = atNode J n := fun n =>
    ((sym.route n.s).reflectQ ..).symm
  have mr : ∀ n, atNode J (turn n) = atNode J n := fun n =>
    ((sym.route n.s).reflectR ..).symm
  unfold orient
  apply prefer_eq <;> apply prefer_eq <;> simp only [axesEq, mq, mr]

abbrev Edge := P × Node
structure Eqn where
  pivot : P
  rhs : List Edge
  deriving Repr

def linear (d : K) (J : Family K) : List Edge → K
  | [] => 0
  | (p,i) :: xs => P.ev d p * atNode J i + linear d J xs

def Valid (d : K) (J : Family K) (i : Node) (r : Eqn) : Prop :=
  P.ev d r.pivot * atNode J i = linear d J r.rhs

end Cert
