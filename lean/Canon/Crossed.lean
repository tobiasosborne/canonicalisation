import Canon.CrossedNumber

/-!
The crossed braided category of toric code e-m duality defects.
The laws are stated for arbitrary scalar data on the six charges.
`coherent` proves them for all eight published choices of sign, in every
commutative ring with a primitive sixteenth root of unity and 1/√2.
-/
universe u v

namespace Canon.Crossed

inductive Charge where
  | one | e | m | psi | plus | minus
  deriving DecidableEq, Repr
open Charge

def all : List Charge := [one, e, m, psi, plus, minus]

@[simp] theorem mem_all (a : Charge) : a ∈ all := by cases a <;> decide

/-- True for the two defects. -/
def grade : Charge → Bool
  | plus | minus => true
  | _ => false

/-- The symmetry exchanges e and m and fixes the other charges. -/
def act : Bool → Charge → Charge
  | true, e => m
  | true, m => e
  | _, a => a

def fuse : Charge → Charge → List Charge
  | one, b => [b]
  | a, one => [a]
  | e, e | m, m | psi, psi => [one]
  | e, m | m, e => [psi]
  | e, psi | psi, e => [m]
  | m, psi | psi, m => [e]
  | psi, plus | plus, psi => [plus]
  | psi, minus | minus, psi => [minus]
  | e, plus | m, plus | plus, e | plus, m => [minus]
  | e, minus | m, minus | minus, e | minus, m => [plus]
  | plus, plus | minus, minus => [one, psi]
  | plus, minus | minus, plus => [e, m]

/-- Position in `all`. Equality of these literals is fast in the kernel. -/
def index : Charge → Nat
  | one => 0 | e => 1 | m => 2 | psi => 3 | plus => 4 | minus => 5

theorem index_eq {a b : Charge} : index a = index b ↔ a = b := by
  cases a <;> cases b <;> decide

/-- `allowed a b c` means that c occurs in a × b. -/
def allowed (a b c : Charge) : Bool := (fuse a b).any fun x => Nat.beq (index c) (index x)

/-- Scalar tables. `Rinv` holds the inverses of R. Entries forbidden by
fusion are zero in the solutions below and never decide a law. -/
structure Data (α : Type u) where
  F : Charge → Charge → Charge → Charge → Charge → Charge → α
  R : Charge → Charge → Charge → α
  Rinv : Charge → Charge → Charge → α
  U : Bool → Charge → Charge → Charge → α
  eta : Charge → Bool → Bool → α

def Data.map {α : Type u} {β : Type v} (f : α → β) (D : Data α) : Data β where
  F a b c d x y := f (D.F a b c d x y)
  R a b c := f (D.R a b c)
  Rinv a b c := f (D.Rinv a b c)
  U k a b c := f (D.U k a b c)
  eta x g h := f (D.eta x g h)

section Sides
variable {α : Type u} [Add α] [Mul α] [Zero α] [One α] (D : Data α)

/-- Sum over the channels of a × b. -/
def total (a b : Charge) (term : Charge → α) : α :=
  (fuse a b).foldr (fun x sum => term x + sum) 0

def pentagonShort (a b c d t f g k l : Charge) : α := D.F f c d t g l * D.F a b l t f k

def pentagonLong (a b c d t f g k l : Charge) : α :=
  total b c fun h => D.F a b c g f h * (D.F a h d t g k * D.F b c d k h l)

/-- Braid c past a and then b. -/
def ccwSteps (a b c d x y : Charge) : α :=
  D.R a c x * (D.F a c (act (grade c) b) d x y * D.R b c y)

/-- Braid c past the product of a and b after moving it with U. -/
def ccwProduct (a b c d x y : Charge) : α :=
  total a b fun f =>
    D.F c (act (grade c) a) (act (grade c) b) d x (act (grade c) f) *
      (D.U (grade c) a b f * (D.R f c d * D.F a b c d f y))

def cwSteps (a b c d x y : Charge) : α :=
  D.Rinv c a x * (D.F a (act (grade a) c) b d x y * D.Rinv (act (grade a) c) b y)

def cwProduct (a b c d x y : Charge) : α :=
  total a b fun f =>
    D.F c a b d x f *
      (D.eta c (grade a) (grade b) *
        (D.Rinv c f d * D.F a b (act (grade b) (act (grade a) c)) d f y))

end Sides

/-- The coherence laws of a multiplicity-free crossed braided category with
these fusion rules. The group has order two, so inverses are omitted. -/
structure Coherent {A : Type u} [Lean.Grind.CommRing A] (D : Data A) : Prop where
  unit_F : ∀ a b c d x y, allowed a b x → allowed x c d → allowed b c y → allowed a y d →
    a = one ∨ b = one ∨ c = one → D.F a b c d x y = 1
  unit_R : ∀ a, D.R a one a = 1 ∧ D.R one a a = 1
  unit_U : ∀ k a b c, allowed a b c → k = false ∨ a = one ∨ b = one → D.U k a b c = 1
  unit_eta : ∀ x g h, x = one ∨ g = false ∨ h = false → D.eta x g h = 1
  /-- Rows of each F block are orthonormal. The entries below are real. -/
  orthogonal : ∀ a b c d x z, allowed a b x → allowed x c d → allowed a b z → allowed z c d →
    total b c (fun y => D.F a b c d x y * D.F a b c d z y) = if x = z then 1 else 0
  inverse : ∀ a b c, allowed a b c → D.R a b c * D.Rinv a b c = 1
  pentagon : ∀ a b c d t f g k l,
    allowed a b f → allowed f c g → allowed g d t → allowed c d l → allowed b l k →
    allowed a k t → pentagonShort D a b c d t f g k l = pentagonLong D a b c d t f g k l
  counterclockwise : ∀ a b c d x y,
    allowed a c x → allowed x (act (grade c) b) d → allowed b c y → allowed a y d →
    ccwSteps D a b c d x y = ccwProduct D a b c d x y
  clockwise : ∀ a b c d x y,
    allowed c a x → allowed x b d → allowed (act (grade a) c) b y → allowed a y d →
    cwSteps D a b c d x y = cwProduct D a b c d x y
  /-- Successive actions differ from the product by a monoidal isomorphism. -/
  action : ∀ k l a b c, allowed a b c →
    D.eta a k l * (D.eta b k l * (D.U l (act k a) (act k b) (act k c) * D.U k a b c)) =
      D.U (k ^^ l) a b c * D.eta c k l
  cocycle : ∀ x g h k,
    D.eta (act g x) h k * D.eta x g (h ^^ k) = D.eta x g h * D.eta x (g ^^ h) k
  invariant_F : ∀ k a b c d x y,
    allowed a b x → allowed x c d → allowed b c y → allowed a y d →
    D.U k (act k a) (act k b) (act k x) * (D.U k (act k x) (act k c) (act k d) *
      D.F (act k a) (act k b) (act k c) (act k d) (act k x) (act k y)) =
    D.F a b c d x y * (D.U k (act k b) (act k c) (act k y) *
      D.U k (act k a) (act k y) (act k d))
  invariant_R : ∀ k a b c, allowed a b c →
    D.eta (act k a) (grade b) k * (D.U k (act k b) (act k (act (grade b) a)) (act k c) *
      D.R (act k a) (act k b) (act k c)) =
    D.eta (act k a) k (grade b) * (D.R a b c * D.U k (act k a) (act k b) (act k c))

/-! ### The published solutions -/

/-- True for the magnetic part of an anyon, or of a channel of two defects. -/
def magnetic : Charge → Bool
  | m | psi => true
  | _ => false

def electric : Charge → Bool
  | e | psi => true
  | _ => false

/-- Each field is true when the corresponding sign is -1. -/
structure Signs where
  schur : Bool
  electric : Bool
  fermion : Bool
  deriving DecidableEq, Repr

/-- The phase exponent of -1 or 1. -/
def flip (negative : Bool) : Nat := bif negative then 8 else 0

/-- The integer -1 or 1 modulo 16. -/
def orient (negative : Bool) : Nat := bif negative then 15 else 1

def side (a : Charge) : Nat := orient (Nat.beq (index a) 5)

def halfSpin : Charge → Nat
  | psi => 4
  | _ => 0

/-- Exponent of the defect phase t = √κ exp(iπ s_ψ / 8). -/
def basic (s : Signs) : Nat := (bif s.schur then 4 else 0) + orient s.fermion

def solutionF (schur : Bool) (a b c d x y : Charge) : Sum :=
  bif allowed a b x && allowed x c d && allowed b c y && allowed a y d then
    match grade a, grade b, grade c with
    | false, true, false => root (flip (magnetic a && magnetic c))
    | true, false, true => root (flip (magnetic b && magnetic d))
    | true, true, true => [⟨flip (schur ^^ (magnetic x && magnetic y)), 1⟩]
    | _, _, _ => root 0
  else 0

/-- Exponent of R on an allowed vertex. -/
def braid (s : Signs) (a b c : Charge) : Nat :=
  match grade a, grade b with
  | false, false => flip (electric a && magnetic b)
  | false, true => halfSpin a
  | true, false =>
    flip (s.electric && (electric b ^^ magnetic b)) +
      bif magnetic b then 4 * side a * orient s.fermion else 0
  | true, true =>
    flip (s.electric && !Nat.beq (index a) (index b)) + side a * basic s * bif magnetic c then 13 else 1

/-- Exponent of U for the nontrivial group element. -/
def move (s : Signs) (a b c : Charge) : Nat :=
  let quarter (x : Charge) (side : Nat) : Nat :=
    match x with
    | one => 0
    | e => flip (s.schur ^^ s.electric) + 2 * side * orient s.fermion
    | m => flip (s.schur ^^ s.electric) + 30 * side * orient s.fermion
    | _ => 4 + 4 * side * orient s.fermion + 8
  match grade a, grade b with
  | false, false =>
    halfSpin a + halfSpin b + 15 * halfSpin c + flip (magnetic a && electric b)
  | false, true => quarter a (side b)
  | true, false => quarter b (bif Nat.beq (index b) 3 then side a else 15 * side a)
  | true, true => quarter c (side a)

/-- The solution of Barkeshli, Bonderson, Cheng and Wang, with formal entries. -/
def solution (s : Signs) : Data Sum where
  F := solutionF s.schur
  R a b c := bif allowed a b c then root (braid s a b c) else 0
  Rinv a b c := bif allowed a b c then root (15 * braid s a b c) else 0
  U k a b c := bif allowed a b c then (bif k then root (move s a b c) else root 0) else 0
  eta _ _ _ := root 0

/-! ### Decisions over formal sums

Each check enumerates channels, so the kernel visits only allowed labels.
-/

def forAll (p : Charge → Bool) : Bool := all.all p

def forBoth (p : Bool → Bool) : Bool := p false && p true

def checkUnits (D : Data Sum) : Bool :=
  (forAll fun a => forAll fun b => forAll fun c =>
    if a = one || b = one || c = one then
      (fuse a b).all fun x => (fuse x c).all fun d => (fuse b c).all fun y =>
        !allowed a y d || same (D.F a b c d x y) 1
    else true) &&
  (forAll fun a => same (D.R a one a) 1 && same (D.R one a a) 1) &&
  (forBoth fun k => forAll fun a => forAll fun b =>
    if !k || a = one || b = one then (fuse a b).all fun c => same (D.U k a b c) 1 else true) &&
  (forAll fun x => forBoth fun g => forBoth fun h =>
    if x = one || !g || !h then same (D.eta x g h) 1 else true)

def checkOrthogonal (D : Data Sum) : Bool :=
  forAll fun a => forAll fun b => forAll fun c => (fuse a b).all fun x =>
    (fuse x c).all fun d => (fuse a b).all fun z => !allowed z c d ||
      same (total b c fun y => D.F a b c d x y * D.F a b c d z y) (if x = z then 1 else 0)

def checkInverse (D : Data Sum) : Bool :=
  forAll fun a => forAll fun b => (fuse a b).all fun c => same (D.R a b c * D.Rinv a b c) 1

def checkPentagon (D : Data Sum) : Bool :=
  forAll fun a => forAll fun b => forAll fun c => forAll fun d =>
    (fuse a b).all fun f => (fuse f c).all fun g => (fuse g d).all fun t =>
      (fuse c d).all fun l => (fuse b l).all fun k => !allowed a k t ||
        same (pentagonShort D a b c d t f g k l) (pentagonLong D a b c d t f g k l)

def checkCounterclockwise (D : Data Sum) : Bool :=
  forAll fun a => forAll fun b => forAll fun c =>
    (fuse a c).all fun x => (fuse x (act (grade c) b)).all fun d =>
      (fuse b c).all fun y => !allowed a y d ||
        same (ccwSteps D a b c d x y) (ccwProduct D a b c d x y)

def checkClockwise (D : Data Sum) : Bool :=
  forAll fun a => forAll fun b => forAll fun c =>
    (fuse c a).all fun x => (fuse x b).all fun d =>
      (fuse (act (grade a) c) b).all fun y => !allowed a y d ||
        same (cwSteps D a b c d x y) (cwProduct D a b c d x y)

def checkAction (D : Data Sum) : Bool :=
  (forBoth fun k => forBoth fun l =>
    forAll fun a => forAll fun b => (fuse a b).all fun c =>
      same (D.eta a k l * (D.eta b k l * (D.U l (act k a) (act k b) (act k c) * D.U k a b c)))
        (D.U (k ^^ l) a b c * D.eta c k l)) &&
  (forAll fun x => forBoth fun g => forBoth fun h => forBoth fun k =>
    same (D.eta (act g x) h k * D.eta x g (h ^^ k)) (D.eta x g h * D.eta x (g ^^ h) k))

def checkInvariance (D : Data Sum) : Bool :=
  (forBoth fun k => forAll fun a => forAll fun b => forAll fun c =>
    (fuse a b).all fun x => (fuse x c).all fun d => (fuse b c).all fun y => !allowed a y d ||
      same (D.U k (act k a) (act k b) (act k x) * (D.U k (act k x) (act k c) (act k d) *
          D.F (act k a) (act k b) (act k c) (act k d) (act k x) (act k y)))
        (D.F a b c d x y * (D.U k (act k b) (act k c) (act k y) *
          D.U k (act k a) (act k y) (act k d)))) &&
  (forBoth fun k => forAll fun a => forAll fun b => (fuse a b).all fun c =>
    same (D.eta (act k a) (grade b) k * (D.U k (act k b) (act k (act (grade b) a)) (act k c) *
        D.R (act k a) (act k b) (act k c)))
      (D.eta (act k a) k (grade b) * (D.R a b c * D.U k (act k a) (act k b) (act k c))))

/-- Decide every coherence law. -/
def check (D : Data Sum) : Bool :=
  checkUnits D && checkOrthogonal D && checkInverse D && checkPentagon D &&
  checkCounterclockwise D && checkClockwise D && checkAction D && checkInvariance D

theorem mem_fuse {a b c : Charge} : c ∈ fuse a b ↔ allowed a b c = true := by
  simp [allowed, Nat.beq_eq, index_eq]

@[simp] theorem forAll_iff {p : Charge → Bool} : forAll p = true ↔ ∀ a, p a = true := by
  simp [forAll]

@[simp] theorem forBoth_iff {p : Bool → Bool} : forBoth p = true ↔ ∀ b, p b = true := by
  simp only [forBoth, Bool.and_eq_true]
  exact ⟨fun h b => by cases b <;> simp [h], fun h => ⟨h false, h true⟩⟩

section Sound
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

theorem Root.value_total (a b : Charge) (f : Charge → Sum) :
    w.value (total a b f) = total a b fun x => w.value (f x) := by
  unfold total
  induction fuse a b with
  | nil => exact w.value_zero
  | cons x xs ih => simp only [List.foldr_cons, w.value_add, ih]

/-- An accepted table represents a coherent category in every such ring. -/
theorem check_sound {D : Data Sum} (ok : check D = true) : Coherent (D.map w.value) := by
  simp only [check, checkUnits, checkOrthogonal, checkInverse, checkPentagon,
    checkCounterclockwise, checkClockwise, checkAction, checkInvariance, Bool.and_eq_true,
    forAll_iff, forBoth_iff, List.all_eq_true, mem_fuse, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨unitF, unitR⟩, unitU⟩, unitEta⟩, orthogonal⟩, inverse⟩, pentagon⟩, ccw⟩, cw⟩,
    ⟨action, cocycle⟩⟩, ⟨invariantF, invariantR⟩⟩ := ok
  have drop {p : Bool} {q : Prop} (h : p = false ∨ q) (hp : p = true) : q :=
    h.resolve_left (by simp [hp])
  constructor
  · intro a b c d x y h1 h2 h3 h4 unit
    have h := unitF a b c
    rw [ite_eq_left (by rcases unit with h | h | h <;> simp [h])] at h
    simp only [List.all_eq_true, mem_fuse, Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [← w.value_one]
    exact w.same_sound (drop (h x h1 d h2 y h3) h4)
  · intro a
    rw [← w.value_one]
    exact ⟨w.same_sound (unitR a).1, w.same_sound (unitR a).2⟩
  · intro k a b c h1 unit
    have h := unitU k a b
    rw [ite_eq_left (by rcases unit with h | h | h <;> simp [h])] at h
    simp only [List.all_eq_true, mem_fuse] at h
    rw [← w.value_one]
    exact w.same_sound (h c h1)
  · intro x g h unit
    have ok := unitEta x g h
    rw [ite_eq_left (by rcases unit with h | h | h <;> simp [h])] at ok
    rw [← w.value_one]
    exact w.same_sound ok
  · intro a b c d x z h1 h2 h3 h4
    have h := w.same_sound (drop (orthogonal a b c x h1 d h2 z h3) h4)
    simp only [w.value_total, w.value_mul] at h
    rw [show w.value (if x = z then 1 else 0) = if x = z then 1 else 0 by
      split <;> simp only [w.value_one, w.value_zero]] at h
    exact h
  · intro a b c h1
    have h := w.same_sound (inverse a b c h1)
    rwa [w.value_mul, w.value_one] at h
  · intro a b c d t f g k l h1 h2 h3 h4 h5 h6
    have h := w.same_sound (drop (pentagon a b c d f h1 g h2 t h3 l h4 k h5) h6)
    simp only [pentagonShort, pentagonLong, w.value_total, w.value_mul] at h
    exact h
  · intro a b c d x y h1 h2 h3 h4
    have h := w.same_sound (drop (ccw a b c x h1 d h2 y h3) h4)
    simp only [ccwSteps, ccwProduct, w.value_total, w.value_mul] at h
    exact h
  · intro a b c d x y h1 h2 h3 h4
    have h := w.same_sound (drop (cw a b c x h1 d h2 y h3) h4)
    simp only [cwSteps, cwProduct, w.value_total, w.value_mul] at h
    exact h
  · intro k l a b c h1
    have h := w.same_sound (action k l a b c h1)
    simp only [w.value_mul] at h
    exact h
  · intro x g h k
    have ok := w.same_sound (cocycle x g h k)
    simp only [w.value_mul] at ok
    exact ok
  · intro k a b c d x y h1 h2 h3 h4
    have h := w.same_sound (drop (invariantF k a b c x h1 d h2 y h3) h4)
    simp only [w.value_mul] at h
    exact h
  · intro k a b c h1
    have h := w.same_sound (invariantR k a b c h1)
    simp only [w.value_mul] at h
    exact h

end Sound

/-! ### The theorem for all eight choices

F depends only on the Frobenius-Schur sign, so its laws need two decisions.
-/

theorem check_F (schur : Bool) :
    checkOrthogonal (solution ⟨schur, false, false⟩) = true ∧
    checkPentagon (solution ⟨schur, false, false⟩) = true := by
  cases schur <;> decide +kernel

theorem check_rest (s : Signs) :
    checkUnits (solution s) = true ∧ checkInverse (solution s) = true ∧
    checkCounterclockwise (solution s) = true ∧ checkClockwise (solution s) = true ∧
    checkAction (solution s) = true ∧ checkInvariance (solution s) = true := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide +kernel

theorem check_solution (s : Signs) : check (solution s) = true := by
  obtain ⟨units, inverse, ccw, cw, action, invariance⟩ := check_rest s
  have orthogonal : checkOrthogonal (solution s) = true := (check_F s.schur).1
  have pentagon : checkPentagon (solution s) = true := (check_F s.schur).2
  simp [check, units, inverse, ccw, cw, action, invariance, orthogonal, pentagon]

/-- Every published solution satisfies every crossed coherence law. -/
theorem coherent {A : Type u} [Lean.Grind.CommRing A] (w : Root A) (s : Signs) :
    Coherent ((solution s).map w.value) :=
  check_sound w (check_solution s)

end Canon.Crossed
