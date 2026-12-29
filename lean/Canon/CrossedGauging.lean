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
def sectorSum {α : Type u} [Add α] [Zero α] (g h : Bool) (term : Charge → α) : α :=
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

def layerSum (term : Ising → Sum) : Sum := isingAll.foldr (fun x sum => term x + sum) 0

/-- S² = 1 and Verlinde's formula S_ax S_bx = S_0x Σ_c N_ab^c S_cx for one layer. -/
def checkLayer : Bool :=
  isingAll.all fun a => isingAll.all fun b =>
    same (layerSum fun c => isingS a c * isingS c b) (if a = b then 1 else 0) &&
    isingAll.all fun x => same (isingS a x * isingS b x) (isingS .one x *
      layerSum fun c => List.replicate (isingFusion a b c) ⟨0, 0⟩ * isingS c x)

/-- TSTST = ζ^v S for the layer with vortex twist ζ^v. -/
def checkWord (v : Nat) : Bool :=
  isingAll.all fun a => isingAll.all fun b =>
    same (root (isingSpin v a) * (layerSum (fun c => isingS a c *
      (root (isingSpin v c) * isingS c b)) * root (isingSpin v b))) (root v * isingS a b)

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

theorem check_ising_layer : checkLayer = true := by decide +kernel

theorem check_word (s : Signs) :
    checkWord (spin s minus) = true ∧ checkWord (spin s plus) = true := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide +kernel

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

theorem Root.value_sector (g h : Bool) (term : Charge → Sum) :
    w.value (sectorSum g h term) = sectorSum g h fun x => w.value (term x) := by
  have step (xs : List Charge) :
      w.value (xs.foldr (fun x sum =>
        bif (grade x == g) && fixes h x then term x + sum else sum) 0) =
      xs.foldr (fun x sum =>
        bif (grade x == g) && fixes h x then w.value (term x) + sum else sum) 0 := by
    induction xs with
    | nil => exact w.value_zero
    | cons x xs ih =>
      simp only [List.foldr_cons]
      cases (grade x == g) && fixes h x
      · exact ih
      · exact (w.value_add _ _).trans (congrArg _ ih)
  exact step all

/-- TSTST = S from the sector of `a` (grade g, fixed by h) to that of `b`. -/
theorem sector_word (s : Signs) (a b : Charge) (h : linked a b = true) :
    w.value (twist s a) * (sectorSum (grade a ^^ grade b) (grade a) (fun x =>
        w.value (link s a x) * (w.value (twist s x) * w.value (link s x b))) *
          w.value (twist s b)) = w.value (link s a b) := by
  have ok := check_sectors s
  simp only [checkSectors, Bool.and_eq_true, forAll_iff] at ok
  have := (ok a b).1
  simp only [h, Bool.not_true, Bool.false_or] at this
  have := w.same_sound this
  simpa only [w.value_mul, w.value_sector] using this

/-- Each sector map S has orthonormal rows. -/
theorem sector_orthonormal (s : Signs) (h : Bool) (a b : Charge) (g : grade a = grade b)
    (ha : fixes h a = true) (hb : fixes h b = true) :
    sectorSum h (grade a) (fun x => w.value (link s a x) * w.value (link s b x)) =
      (if a = b then 1 else 0 : A) := by
  have ok := check_sectors s
  simp only [checkSectors, Bool.and_eq_true, forAll_iff, forBoth_iff] at ok
  have := (ok a b).2 h
  simp only [ha, hb, g, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or] at this
  have := w.same_sound this
  simp only [w.value_mul, w.value_sector, ← g] at this
  refine this.trans ?_
  split <;> simp only [w.value_one, w.value_zero]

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

@[simp] theorem mem_isingAll (a : Ising) : a ∈ isingAll := by cases a <;> decide

/-- A sum over pairs of a product is the product of the sums over the layers. -/
theorem pair_product (f g : Ising → A) :
    pairs.foldr (fun z sum => f z.1 * g z.2 + sum) 0 =
      isingAll.foldr (fun a sum => f a + sum) 0 * isingAll.foldr (fun a sum => g a + sum) 0 := by
  simp only [pairs, isingAll, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil]
  grind

theorem layer_square (a b : Ising) :
    isingAll.foldr (fun c sum => w.value (isingS a c) * w.value (isingS c b) + sum) 0 =
      (if a = b then 1 else 0 : A) := by
  have h := check_ising_layer
  simp only [checkLayer, List.all_eq_true, Bool.and_eq_true] at h
  have := w.same_sound (h a (mem_isingAll a) b (mem_isingAll b)).1
  simp only [layerSum, w.value_sum, w.value_mul] at this
  refine this.trans ?_
  split <;> simp only [w.value_one, w.value_zero]

theorem layer_verlinde (a b x : Ising) :
    w.value (isingS a x) * w.value (isingS b x) = w.value (isingS .one x) *
      isingAll.foldr (fun c sum => (isingFusion a b c : A) * w.value (isingS c x) + sum) 0 := by
  have h := check_ising_layer
  simp only [checkLayer, List.all_eq_true, Bool.and_eq_true] at h
  have := w.same_sound ((h a (mem_isingAll a) b (mem_isingAll b)).2 x (mem_isingAll x))
  simpa only [layerSum, w.value_sum, w.value_mul, w.value_replicate] using this

theorem layer_word {v : Nat} (h : checkWord v = true) (a b : Ising) :
    w.value (root (isingSpin v a)) * (isingAll.foldr (fun c sum => w.value (isingS a c) *
        (w.value (root (isingSpin v c)) * w.value (isingS c b)) + sum) 0 *
          w.value (root (isingSpin v b))) =
      w.value (root v) * w.value (isingS a b) := by
  simp only [checkWord, List.all_eq_true] at h
  have := w.same_sound (h a (mem_isingAll a) b (mem_isingAll b))
  simpa only [layerSum, w.value_sum, w.value_mul] using this

theorem value_root_add (i j : Nat) :
    w.value (root (i + j)) = w.value (root i) * w.value (root j) := by
  have h : w.zeta ^ (i + j) = w.zeta ^ i * w.zeta ^ j := Lean.Grind.Semiring.pow_add ..
  simp only [root, Root.value, Lean.Grind.Semiring.pow_zero, w.period, h]
  grind

/-- The vortex twists of the two layers are inverse, so the Gauss phases cancel. -/
theorem opposite_phases (s : Signs) :
    w.value (root (spin s minus)) * w.value (root (spin s plus)) = 1 := by
  rw [← value_root_add, ← w.value_one]
  apply w.same_sound
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide

/-- The pair satisfies S² = 1, TSTST = S and the Verlinde formula. -/
theorem pair_modular (s : Signs) (x y z : Ising × Ising) :
    pairs.foldr (fun u sum => w.value (pairS x u) * w.value (pairS u y) + sum) 0 =
      (if x = y then 1 else 0) ∧
    w.value (pairTwist s x) * (pairs.foldr (fun u sum => w.value (pairS x u) *
        (w.value (pairTwist s u) * w.value (pairS u y)) + sum) 0 * w.value (pairTwist s y)) =
      w.value (pairS x y) ∧
    w.value (pairS x z) * w.value (pairS y z) = w.value (pairS (.one, .one) z) *
      pairs.foldr (fun u sum => (pairFusion x y u : A) * w.value (pairS u z) + sum) 0 := by
  have swap (p q r t : A) : p * q * (r * t) = p * r * (q * t) := by grind
  have swap' (p q r t u v : A) : p * q * (r * t * (u * v)) = p * (r * u) * (q * (t * v)) := by
    grind
  simp only [pairS, pairTwist, pairFusion, w.value_mul, value_root_add,
    Lean.Grind.Semiring.natCast_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [swap]
    rw [pair_product (fun a => w.value (isingS x.1 a) * w.value (isingS a y.1))
      (fun a => w.value (isingS x.2 a) * w.value (isingS a y.2)), layer_square, layer_square]
    rcases x with ⟨a, b⟩
    rcases y with ⟨c, d⟩
    by_cases h : a = c <;> by_cases k : b = d <;> simp [h, k] <;> grind
  · simp only [swap']
    rw [pair_product (fun a => w.value (isingS x.1 a) *
        (w.value (root (isingSpin (spin s minus) a)) * w.value (isingS a y.1)))
      (fun a => w.value (isingS x.2 a) *
        (w.value (root (isingSpin (spin s plus) a)) * w.value (isingS a y.2)))]
    have left := layer_word w (check_word s).1 x.1 y.1
    have right := layer_word w (check_word s).2 x.2 y.2
    have phase := opposite_phases w s
    grind
  · have split (u : Ising × Ising) :
        (isingFusion x.1 y.1 u.1 : A) * (isingFusion x.2 y.2 u.2 : A) *
          (w.value (isingS u.1 z.1) * w.value (isingS u.2 z.2)) =
        isingFusion x.1 y.1 u.1 * w.value (isingS u.1 z.1) *
          (isingFusion x.2 y.2 u.2 * w.value (isingS u.2 z.2)) := swap ..
    simp only [split]
    rw [pair_product (fun a => (isingFusion x.1 y.1 a : A) * w.value (isingS a z.1))
      (fun a => (isingFusion x.2 y.2 a : A) * w.value (isingS a z.2)),
      swap, layer_verlinde, layer_verlinde, swap]

end Value

/-- The nine labels give nine different pairs. -/
theorem layers_bijective (s : Signs) :
    (gauged.map (layers s)).Nodup ∧ ∀ x, x ∈ gauged.map (layers s) := by
  rcases s with ⟨schur, electric, fermion⟩
  cases fermion <;> refine ⟨?_, ?_⟩ <;>
  first
  | (cases schur <;> cases electric <;> decide)
  | (rintro ⟨a, b⟩; cases schur <;> cases electric <;> cases a <;> cases b <;> decide)

/-- The right vortex exponents are −1 or 1 for κ = 1, and 3 or 5 for κ = −1.
The partner has the opposite exponent. Odd characters add 8 modulo 16. -/
theorem vortex_twists (s : Signs) :
    spin s plus % 16 = (match s.schur, s.fermion with
      | false, false => 15 | false, true => 1 | true, false => 3 | true, true => 5) ∧
    (spin s plus + spin s minus) % 16 = 0 := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide

end Canon.Crossed
