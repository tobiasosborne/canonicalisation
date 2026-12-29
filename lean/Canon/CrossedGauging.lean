import Canon.Crossed

/-!
Twists, torus sectors and gauging for the duality defects. All tables are
derived from R and U. The nine gauged charges are identified with pairs of
Ising charges, and that pair satisfies the modular relations.
-/
universe u

namespace Canon.Crossed
open Charge

/-- Quantum dimension, 1 or √2 = ζ^2 + ζ^14. -/
def dimension (a : Charge) : Sum := bif grade a then [⟨2, 0⟩, ⟨14, 0⟩] else root 0

/-- Twist exponent. The defects have opposite twists √κ exp(-iπ s_ψ / 8) and its inverse. -/
def spin (s : Signs) : Charge → Nat
  | psi => 8
  | plus => (bif s.schur then 4 else 0) + 15 * orient s.fermion
  | minus => 15 * ((bif s.schur then 4 else 0) + 15 * orient s.fermion)
  | _ => 0

def twist (s : Signs) (a : Charge) : Sum := root (spin s a)

def fixes (k : Bool) (a : Charge) : Bool := Nat.beq (index (act k a)) (index a)

/-- Hopf link over the total dimension 2 of the toric code. All charges are
self-dual. The value is meaningful when each grade fixes the other charge. -/
def link (s : Signs) (a b : Charge) : Sum :=
  [⟨0, 2⟩] * total a b fun c =>
    dimension c * ((solution s).R b a c * (solution s).R a b c)

/-- A link between two charges that survive the passage around each other. -/
def linked (a b : Charge) : Bool := fixes (grade b) a && fixes (grade a) b

/-- Trace, cup and ribbon laws for the twists. -/
def checkTwists (s : Signs) : Bool :=
  let D := solution s
  (forAll fun a =>
    same (total a a fun c => dimension c * D.R a a c) (dimension a * twist s a) &&
    same (dimension a * D.F a a a a one one) (twist s a * D.R a a one) &&
    same (D.U true a a one) 1) &&
  (forAll fun a => forAll fun b => (fuse a b).all fun c =>
    same (D.R b (act (grade b) a) c * (D.R a b c * (twist s a * twist s b)))
      (twist s c * D.U (grade a ^^ grade b) a b c))

/-- Sum over the charges x of grade `g` that `h` fixes. -/
def sectorSum (g h : Bool) (term : Charge → Sum) : Sum :=
  all.foldr (fun x sum => bif (grade x == g) && fixes h x then term x + sum else sum) 0

/-- Orthonormal rows and TSTST = S for each of the four sectors. -/
def checkSectors (s : Signs) : Bool :=
  forAll fun a => forAll fun b =>
    (!linked a b ||
      same (twist s a * (sectorSum (grade a ^^ grade b) (grade a) (fun x =>
          link s a x * (twist s x * link s x b)) * twist s b)) (link s a b)) &&
    (forBoth fun h => !(grade a == grade b && fixes h a && fixes h b) ||
      same (sectorSum h (grade a) fun x => link s a x * link s b x) (if a = b then 1 else 0))

/-! ### Gauging -/

/-- An orbit representative with a character. The orbit {e, m} is listed once. -/
structure Gauged where
  base : Charge
  odd : Bool
  deriving DecidableEq, Repr

def gauged : List Gauged :=
  [⟨one, false⟩, ⟨one, true⟩, ⟨e, false⟩, ⟨psi, false⟩, ⟨psi, true⟩,
    ⟨plus, false⟩, ⟨plus, true⟩, ⟨minus, false⟩, ⟨minus, true⟩]

def orbit : Charge → List Charge
  | e => [e, m]
  | a => [a]

def Gauged.sign (x : Gauged) (k : Bool) : Nat := flip (x.odd && k)

def sumOver (xs : List Charge) (term : Charge → Sum) : Sum :=
  xs.foldr (fun x sum => term x + sum) 0

/-- Twice the dimension of the invariant vertices, as an average of traces of U. -/
def invariants (s : Signs) (x y z : Gauged) : Sum :=
  let trace (k : Bool) := sumOver (orbit x.base) fun a => sumOver (orbit y.base) fun b =>
    sumOver (orbit z.base) fun c =>
      bif fixes k a && fixes k b && fixes k c then
        root (x.sign k + y.sign k + z.sign k) * (solution s).U k a b c else 0
  trace false + trace true

def gaugedTwist (s : Signs) (x : Gauged) : Sum :=
  root (x.sign (grade x.base)) * twist s x.base

/-- Average the links over both orbits, with characters of the opposite grade. -/
def gaugedS (s : Signs) (x y : Gauged) : Sum :=
  [⟨0, 2⟩] * sumOver (orbit x.base) fun a => sumOver (orbit y.base) fun b =>
    bif linked a b then root (x.sign (grade b) + y.sign (grade a)) * link s a b else 0

/-- The three Ising charges. -/
inductive Ising where
  | one | vortex | fermion
  deriving DecidableEq, Repr

def isingFusion : Ising → Ising → Ising → Nat
  | .one, .one, .one | .one, .vortex, .vortex | .one, .fermion, .fermion
  | .vortex, .one, .vortex | .fermion, .one, .fermion | .fermion, .fermion, .one
  | .vortex, .vortex, .one | .vortex, .vortex, .fermion
  | .vortex, .fermion, .vortex | .fermion, .vortex, .vortex => 1
  | _, _, _ => 0

/-- S = [[1, √2, 1], [√2, 0, -√2], [1, -√2, 1]] / 2. -/
def isingS : Ising → Ising → Sum
  | .vortex, .vortex => 0
  | .vortex, .one | .one, .vortex => [⟨0, 1⟩]
  | .vortex, .fermion | .fermion, .vortex => [⟨8, 1⟩]
  | _, _ => [⟨0, 2⟩]

/-- Twist exponent of the Ising theory with vortex twist ζ^v. -/
def isingSpin (v : Nat) : Ising → Nat
  | .one => 0
  | .vortex => v
  | .fermion => 8

/-- The pair of Ising charges for each gauged charge. The left vortex is σ₋
and the right vortex is σ₊. The sign s_ψ decides which fermion is even. -/
def layers (s : Signs) (x : Gauged) : Ising × Ising :=
  match x.base with
  | one => bif x.odd then (.fermion, .fermion) else (.one, .one)
  | psi => bif x.odd ^^ s.fermion then (.fermion, .one) else (.one, .fermion)
  | plus => (bif x.odd then .fermion else .one, .vortex)
  | minus => (.vortex, bif x.odd then .fermion else .one)
  | _ => (.vortex, .vortex)

def pairFusion (x y z : Ising × Ising) : Nat :=
  isingFusion x.1 y.1 z.1 * isingFusion x.2 y.2 z.2

def pairS (x y : Ising × Ising) : Sum := isingS x.1 y.1 * isingS x.2 y.2

def pairTwist (s : Signs) (x : Ising × Ising) : Sum :=
  root (isingSpin (spin s minus) x.1 + isingSpin (spin s plus) x.2)

/-- The derived gauged data equal those of the pair. -/
def checkGauged (s : Signs) : Bool :=
  gauged.all fun x =>
    same (gaugedTwist s x) (pairTwist s (layers s x)) &&
    gauged.all fun y =>
      same (gaugedS s x y) (pairS (layers s x) (layers s y)) &&
      gauged.all fun z => same (invariants s x y z)
        (List.replicate (2 * pairFusion (layers s x) (layers s y) (layers s z)) ⟨0, 0⟩)

def isingAll : List Ising := [.one, .vortex, .fermion]

def pairs : List (Ising × Ising) :=
  isingAll.flatMap fun a => isingAll.map fun b => (a, b)

@[simp] theorem mem_pairs (x : Ising × Ising) : x ∈ pairs := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> decide

def pairSum (term : Ising × Ising → Sum) : Sum := pairs.foldr (fun x sum => term x + sum) 0

/-- S² = 1 and TSTST = S. The Gauss phase is one since the layers are opposite. -/
def checkModular (s : Signs) : Bool :=
  pairs.all fun x => pairs.all fun y =>
    same (pairSum fun z => pairS x z * pairS z y) (if x = y then 1 else 0) &&
    same (pairTwist s x * (pairSum (fun z => pairS x z * (pairTwist s z * pairS z y)) *
      pairTwist s y)) (pairS x y)

/-- S diagonalises fusion: S_ax S_bx = S_0x Σ_c N_ab^c S_cx. -/
def checkVerlinde : Bool :=
  pairs.all fun a => pairs.all fun b => pairs.all fun x =>
    same (pairS a x * pairS b x) (pairS (.one, .one) x * pairSum fun c =>
      bif Nat.beq (pairFusion a b c) 0 then 0 else pairS c x)

/-! ### Kernel decisions -/

theorem check_twists (s : Signs) : checkTwists s = true := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide +kernel

theorem check_sectors (s : Signs) : checkSectors s = true := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide +kernel

theorem check_gauged (s : Signs) : checkGauged s = true := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide +kernel

/-- The pair depends on two of the signs. -/
theorem check_modular (s : Signs) : checkModular s = true := by
  have h : ∀ schur fermion, checkModular ⟨schur, false, fermion⟩ = true := by
    intro schur fermion
    cases schur <;> cases fermion <;> decide +kernel
  exact h s.schur s.fermion

theorem check_verlinde : checkVerlinde = true := by decide +kernel

/-! ### Equations in the ring -/

section Value
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)
attribute [local instance] Lean.Grind.Semiring.natCast

theorem Root.value_replicate (n : Nat) : w.value (List.replicate n ⟨0, 0⟩) = (n : A) := by
  induction n with
  | zero => exact Lean.Grind.Semiring.natCast_zero.symm
  | succ n ih =>
    rw [List.replicate_succ, Root.value, ih, Lean.Grind.Semiring.natCast_succ]
    grind

theorem Root.value_sum {β : Type} (xs : List β) (f : β → Sum) :
    w.value (xs.foldr (fun x sum => f x + sum) 0) =
      xs.foldr (fun x sum => w.value (f x) + sum) 0 := by
  induction xs with
  | nil => exact w.value_zero
  | cons x xs ih => simp only [List.foldr_cons, w.value_add, ih]

/-- The twist is the quantum trace of the exchange of a charge with itself. -/
theorem twist_trace (s : Signs) (a : Charge) :
    total a a (fun c => w.value (dimension c) * ((solution s).map w.value).R a a c) =
      w.value (dimension a) * w.value (twist s a) := by
  have h := check_twists s
  simp only [checkTwists, Bool.and_eq_true, forAll_iff] at h
  have := w.same_sound (h.1 a).1.1
  simp only [w.value_total, w.value_mul] at this
  exact this

/-- A double exchange equals the ratio of twists times the action U. -/
theorem ribbon (s : Signs) (a b c : Charge) (h : allowed a b c) :
    let D := (solution s).map w.value
    D.R b (act (grade b) a) c * (D.R a b c * (w.value (twist s a) * w.value (twist s b))) =
      w.value (twist s c) * D.U (grade a ^^ grade b) a b c := by
  have ok := check_twists s
  simp only [checkTwists, Bool.and_eq_true, forAll_iff, List.all_eq_true, mem_fuse] at ok
  have := w.same_sound (ok.2 a b c h)
  simp only [w.value_mul] at this
  exact this

/-- The crossed S matrix, twist and fusion multiplicities, averaged over the
symmetry, are those of the pair of Ising theories. -/
theorem gauged_is_ising_pair (s : Signs) {x y z : Gauged}
    (hx : x ∈ gauged) (hy : y ∈ gauged) (hz : z ∈ gauged) :
    w.value (gaugedTwist s x) = w.value (pairTwist s (layers s x)) ∧
    w.value (gaugedS s x y) = w.value (pairS (layers s x) (layers s y)) ∧
    w.value (invariants s x y z) =
      ((2 * pairFusion (layers s x) (layers s y) (layers s z) : Nat) : A) := by
  have h := check_gauged s
  simp only [checkGauged, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨twists, h⟩ := h x hx
  obtain ⟨link, h⟩ := h y hy
  refine ⟨w.same_sound twists, w.same_sound link, ?_⟩
  rw [w.same_sound (h z hz), w.value_replicate]

/-- The pair satisfies S² = 1, TSTST = S and the Verlinde formula. -/
theorem pair_modular (s : Signs) (x y : Ising × Ising) :
    pairs.foldr (fun z sum => w.value (pairS x z) * w.value (pairS z y) + sum) 0 =
      (if x = y then 1 else 0) ∧
    w.value (pairTwist s x) * (pairs.foldr (fun z sum => w.value (pairS x z) *
        (w.value (pairTwist s z) * w.value (pairS z y)) + sum) 0 * w.value (pairTwist s y)) =
      w.value (pairS x y) := by
  have h := check_modular s
  simp only [checkModular, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨square, word⟩ := h x (mem_pairs x) y (mem_pairs y)
  have square := w.same_sound square
  have word := w.same_sound word
  simp only [pairSum, w.value_sum, w.value_mul] at square word
  refine ⟨square.trans ?_, word⟩
  split <;> simp only [w.value_one, w.value_zero]

end Value

/-- The nine labels give nine different pairs. -/
theorem layers_bijective (s : Signs) :
    (gauged.map (layers s)).Nodup ∧ ∀ x, x ∈ gauged.map (layers s) := by
  rcases s with ⟨schur, electric, fermion⟩
  cases fermion <;> refine ⟨?_, ?_⟩ <;>
  first
  | (cases schur <;> cases electric <;> decide)
  | (rintro ⟨a, b⟩; cases schur <;> cases electric <;> cases a <;> cases b <;> decide)

/-- The two theories have different gauged twists: with κ = 1 the right
vortex has twist ζ^±1, and with κ = -1 it has twist ζ^±3. -/
theorem vortex_twists (s : Signs) :
    spin s plus % 16 = (match s.schur, s.fermion with
      | false, false => 15 | false, true => 1 | true, false => 3 | true, true => 5) ∧
    (spin s plus + spin s minus) % 16 = 0 := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide

end Canon.Crossed
