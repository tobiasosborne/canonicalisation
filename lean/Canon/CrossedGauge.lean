import Canon.Crossed

/-!
Equivalences between the published duality solutions and obstructions to
others. Two of the three signs are gauge. The third is the Frobenius-Schur
indicator, which no change of basis or names can alter.
-/
universe u

namespace Canon.Crossed
open Charge

section Transform
variable {α : Type u} [Mul α]

/-- Rescale the basis vector of the vertex a × b → c by G. -/
def Data.vertexGauge (G Ginv : Charge → Charge → Charge → α) (D : Data α) : Data α where
  F a b c d x y := G a b x * (G x c d * (D.F a b c d x y * (Ginv b c y * Ginv a y d)))
  R a b c := G b (act (grade b) a) c * (D.R a b c * Ginv a b c)
  Rinv a b c := Ginv b (act (grade b) a) c * (D.Rinv a b c * G a b c)
  U k a b c := G (act k a) (act k b) (act k c) * (D.U k a b c * Ginv a b c)
  eta := D.eta

/-- Rescale the action of each group element on each charge by g. -/
def Data.symmetryGauge (g ginv : Charge → Bool → α) (D : Data α) : Data α where
  F := D.F
  R a b c := g a (grade b) * D.R a b c
  Rinv a b c := ginv a (grade b) * D.Rinv a b c
  U k a b c := g a k * (g b k * (ginv c k * D.U k a b c))
  eta x h l := g x (h ^^ l) * (ginv (act h x) l * (ginv x h * D.eta x h l))

/-- Read the tables at new names. -/
def Data.relabel (names : Charge → Charge) (D : Data α) : Data α where
  F a b c d x y := D.F (names a) (names b) (names c) (names d) (names x) (names y)
  R a b c := D.R (names a) (names b) (names c)
  Rinv a b c := D.Rinv (names a) (names b) (names c)
  U k a b c := D.U k (names a) (names b) (names c)
  eta x := D.eta (names x)

end Transform

/-- Equality of all entries that can occur in a law. -/
structure Agree {A : Type u} (D E : Data A) : Prop where
  F : ∀ a b c d x y, allowed a b x → allowed x c d → allowed b c y → allowed a y d →
    D.F a b c d x y = E.F a b c d x y
  R : ∀ a b c, allowed a b c → D.R a b c = E.R a b c
  Rinv : ∀ a b c, allowed a b c → D.Rinv a b c = E.Rinv a b c
  U : ∀ k a b c, allowed a b c → D.U k a b c = E.U k a b c
  eta : ∀ x g h, D.eta x g h = E.eta x g h

def checkAgree (D E : Data Sum) : Bool :=
  (forAll fun a => forAll fun b => forAll fun c => (fuse a b).all fun x => (fuse x c).all fun d =>
    (fuse b c).all fun y => !allowed a y d || same (D.F a b c d x y) (E.F a b c d x y)) &&
  (forAll fun a => forAll fun b => (fuse a b).all fun c =>
    same (D.R a b c) (E.R a b c) && same (D.Rinv a b c) (E.Rinv a b c)) &&
  (forBoth fun k => forAll fun a => forAll fun b => (fuse a b).all fun c =>
    same (D.U k a b c) (E.U k a b c)) &&
  (forAll fun x => forBoth fun g => forBoth fun h => same (D.eta x g h) (E.eta x g h))

section Agreement
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

theorem checkAgree_sound {D E : Data Sum} (ok : checkAgree D E = true) :
    Agree (D.map w.value) (E.map w.value) := by
  simp only [checkAgree, Bool.and_eq_true, forAll_iff, forBoth_iff, List.all_eq_true, mem_fuse,
    Bool.or_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨F, R⟩, U⟩, eta⟩ := ok
  exact ⟨fun a b c d x y h1 h2 h3 h4 => w.same_sound
      ((F a b c x h1 d h2 y h3).resolve_left (by simp [h4])),
    fun a b c h => w.same_sound (R a b c h).1, fun a b c h => w.same_sound (R a b c h).2,
    fun k a b c h => w.same_sound (U k a b c h), fun x g h => w.same_sound (eta x g h)⟩

theorem map_vertexGauge (G Ginv : Charge → Charge → Charge → Sum) (D : Data Sum) :
    (D.vertexGauge G Ginv).map w.value =
      (D.map w.value).vertexGauge (fun a b c => w.value (G a b c))
        (fun a b c => w.value (Ginv a b c)) := by
  simp only [Data.map, Data.vertexGauge, w.value_mul]

theorem map_symmetryGauge (g ginv : Charge → Bool → Sum) (D : Data Sum) :
    (D.symmetryGauge g ginv).map w.value =
      (D.map w.value).symmetryGauge (fun a k => w.value (g a k))
        (fun a k => w.value (ginv a k)) := by
  simp only [Data.map, Data.symmetryGauge, w.value_mul]

end Agreement

/-! ### Redundant signs -/

/-- The vertices whose basis vectors change sign when s_e is reversed. -/
def turned : Charge → Charge → Charge → Bool
  | plus, psi, _ | minus, psi, _ | psi, plus, _ | psi, minus, _
  | e, plus, _ | e, minus, _ | plus, m, _ | minus, m, _
  | minus, plus, e | plus, minus, m | minus, minus, one | plus, plus, psi => true
  | _, _, _ => false

def turn (a b c : Charge) : Sum := root (flip (turned a b c))

theorem check_electric (s : Signs) :
    checkAgree ((solution s).vertexGauge turn turn)
      (solution { s with electric := !s.electric }) = true := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide +kernel

/-- Exchange the two defects. -/
def exchange : Charge → Charge
  | plus => minus
  | minus => plus
  | a => a

/-- A sign on both defects under the nontrivial symmetry. -/
def defectSign (negative : Bool) (a : Charge) (k : Bool) : Sum :=
  root (flip (negative && grade a && k))

theorem check_fermion (s : Signs) :
    checkAgree (((solution s).relabel exchange).symmetryGauge
        (defectSign s.schur) (defectSign s.schur))
      (solution { s with fermion := !s.fermion }) = true := by
  rcases s with ⟨schur, electric, fermion⟩
  cases schur <;> cases electric <;> cases fermion <;> decide +kernel

/-- Glue in the order-two layer with F^{111} = -1 and R^{11} = -i. -/
def Data.stack (D : Data Sum) : Data Sum where
  F a b c d x y := root (flip (grade a && grade b && grade c)) * D.F a b c d x y
  R a b c := root (bif grade a && grade b then 12 else 0) * D.R a b c
  Rinv a b c := root (bif grade a && grade b then 4 else 0) * D.Rinv a b c
  U := D.U
  eta := D.eta

/-- The phase -κ on σ₊ and κ on σ₋ under the nontrivial symmetry. -/
def layerSign (schur : Bool) (a : Charge) (k : Bool) : Sum :=
  root (flip (grade a && k && (schur ^^ Nat.beq (index a) 4)))

theorem check_layer (s : Signs) (h : s.fermion = false) :
    checkAgree ((solution s).stack.symmetryGauge (layerSign s.schur) (layerSign s.schur))
      (solution { s with schur := !s.schur }) = true := by
  rcases s with ⟨schur, electric, fermion⟩
  cases h
  cases schur <;> cases electric <;> decide +kernel

section Equivalences
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- A vertex gauge transformation reverses s_e. -/
theorem electric_redundant (s : Signs) :
    Agree (((solution s).vertexGauge turn turn).map w.value)
      ((solution { s with electric := !s.electric }).map w.value) :=
  checkAgree_sound w (check_electric s)

/-- Renaming the defects and a symmetry gauge reverse s_ψ. -/
theorem fermion_redundant (s : Signs) :
    Agree ((((solution s).relabel exchange).symmetryGauge
        (defectSign s.schur) (defectSign s.schur)).map w.value)
      ((solution { s with fermion := !s.fermion }).map w.value) :=
  checkAgree_sound w (check_fermion s)

/-- Gluing the nontrivial layer exchanges the two theories. -/
theorem layer_exchanges (s : Signs) (h : s.fermion = false) :
    Agree (((solution s).stack.symmetryGauge (layerSign s.schur) (layerSign s.schur)).map w.value)
      ((solution { s with schur := !s.schur }).map w.value) :=
  checkAgree_sound w (check_layer s h)

end Equivalences

/-! ### Invariance of the Frobenius-Schur sign -/

/-- An equivalence of the underlying fusion categories in a strict-unit
gauge: an injective renaming that preserves fusion, and a change of basis at
every vertex. Symmetry gauges leave F alone, so every equivalence of crossed
theories determines one of these. -/
structure FusionEquivalence {A : Type u} [Lean.Grind.CommRing A] (D E : Data A) where
  names : Charge → Charge
  injective : ∀ a b, names a = names b → a = b
  fusion : ∀ a b c, allowed a b c → allowed (names a) (names b) (names c)
  G : Charge → Charge → Charge → A
  Ginv : Charge → Charge → Charge → A
  inverse : ∀ a b c, allowed a b c → G a b c * Ginv a b c = 1
  unit_left : ∀ a, G one a a = 1
  unit_right : ∀ a, G a one a = 1
  F : ∀ a b c d x y, allowed a b x → allowed x c d → allowed b c y → allowed a y d →
    E.F a b c d x y = ((D.relabel names).vertexGauge G Ginv).F a b c d x y

theorem unit_fixed {names : Charge → Charge}
    (fusion : ∀ a b c, allowed a b c → allowed (names a) (names b) (names c)) :
    names one = one := by
  have h := fusion one one one rfl
  revert h
  generalize names one = a
  cases a <;> decide

theorem defect_fixed {names : Charge → Charge}
    (injective : ∀ a b, names a = names b → a = b)
    (fusion : ∀ a b c, allowed a b c → allowed (names a) (names b) (names c)) :
    names plus = plus ∨ names plus = minus := by
  have unit := unit_fixed fusion
  have cup := fusion plus plus one rfl
  have pair := fusion plus plus psi rfl
  have proper : names psi ≠ one := fun h => by
    have := injective psi one (h.trans unit.symm)
    cases this
  rw [unit] at cup
  revert cup pair proper
  generalize names plus = a
  generalize names psi = b
  cases a <;> cases b <;> decide

/-- The two signs of the indicator give inequivalent fusion categories, hence
inequivalent crossed theories, over every nonzero ring. -/
theorem inequivalent {A : Type u} [Lean.Grind.CommRing A] (w : Root A) (nonzero : (1 : A) ≠ 0)
    (s t : Signs) (hs : s.schur = false) (ht : t.schur = true) :
    FusionEquivalence ((solution s).map w.value) ((solution t).map w.value) → False := by
  intro q
  have h := q.F plus plus plus plus one one rfl rfl rfl rfl
  have cup := q.inverse plus plus one rfl
  have right := q.inverse plus one plus rfl
  rw [q.unit_right] at right
  have positive : ∀ a, a = plus ∨ a = minus →
      w.value ((solution s).F a a a a one one) = w.invRoot := by
    intro a ha
    have : same ((solution s).F a a a a one one) [⟨0, 1⟩] = true := by
      rcases ha with rfl | rfl <;> simp only [solution, hs] <;> decide +kernel
    rw [w.same_sound this]
    simp only [Root.value]
    grind
  have negative : w.value ((solution t).F plus plus plus plus one one) = -w.invRoot := by
    have : same ((solution t).F plus plus plus plus one one) [⟨8, 1⟩] = true := by
      simp only [solution, ht]
      decide +kernel
    rw [w.same_sound this]
    simp only [Root.value]
    have := w.eight
    grind
  simp only [Data.map, Data.vertexGauge, Data.relabel, negative,
    unit_fixed q.fusion, positive _ (defect_fixed q.injective q.fusion), q.unit_left] at h
  have eight := w.eight
  have invert := w.invert
  apply nonzero
  -- h says -r = r, while 2 r² = 1.
  have square : (1 + 1) * (w.invRoot * w.invRoot) = 1 := by grind
  have regroup : w.invRoot = -w.invRoot := by
    have collect : ∀ p r x y : A, p * (1 * (r * (x * y))) = p * x * r * (1 * y) := by grind
    rw [collect, cup, right] at h
    grind
  have double : (1 + 1) * w.invRoot = 0 := by grind
  grind

/-! ### Obstructions -/

section Obstruction
variable {A : Type u} [Lean.Grind.CommRing A] {D : Data A}

/-- The action of the duality on the two vertices e × m and m × e differs by
the ratio of their exchanges. This holds in every coherent theory. -/
theorem action_ratio (h : Coherent D) :
    D.U true e m psi * D.R m e psi = D.R e m psi * D.U true m e psi := by
  have move := h.invariant_R true e m psi rfl
  have first := h.unit_eta m false true (by simp)
  have second := h.unit_eta m true false (by simp)
  simp only [act, grade] at move
  rw [first, second, Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.one_mul] at move
  exact move

/-- With the toric code exchanges, the duality cannot act strictly. -/
theorem no_strict_action (h : Coherent D) (em : D.R e m psi = -1) (me : D.R m e psi = 1)
    (two : (1 : A) + 1 ≠ 0) : ¬ (D.U true e m psi = 1 ∧ D.U true m e psi = 1) := by
  rintro ⟨first, second⟩
  have ratio := action_ratio h
  rw [em, me, first, second] at ratio
  apply two
  calc (1 : A) + 1 = 1 * 1 + 1 := by grind
    _ = -1 * 1 + 1 := by rw [ratio]
    _ = 0 := by grind

/-- Braiding the fermion past e is already determined by F. -/
theorem fermion_braiding (h : Coherent D) :
    D.F plus e psi minus minus m * D.R psi e m =
      D.F e plus psi minus minus plus * D.F plus psi e minus plus m := by
  have hexagon := h.counterclockwise plus psi e minus minus m rfl rfl rfl rfl
  have unit := h.unit_U false plus psi plus rfl (by simp)
  have inverse := h.inverse plus e minus rfl
  simp only [ccwSteps, ccwProduct, total, fuse, List.foldr_cons, List.foldr_nil, act, grade] at hexagon
  rw [unit] at hexagon
  grind

/-- Exchange e and m in F alone. -/
def swapped (schur : Bool) (a b c d x y : Charge) : Sum :=
  solutionF schur (act true a) (act true b) (act true c) (act true d) (act true x) (act true y)

/-- This F still solves the unitarity and pentagon equations. -/
theorem swapped_pentagon (schur : Bool) :
    checkOrthogonal { solution ⟨schur, false, false⟩ with F := swapped schur } = true ∧
    checkPentagon { solution ⟨schur, false, false⟩ with F := swapped schur } = true := by
  cases schur <;> decide +kernel

/-- No choice of R, U and eta completes it to a crossed theory in which ψ
and e have the toric code exchange. The pentagon does not imply the heptagon. -/
theorem swapped_obstructed (w : Root A) (h : Coherent D) (schur : Bool)
    (F : D.F = fun a b c d x y => w.value (swapped schur a b c d x y))
    (braid : D.R psi e m = 1) (two : (1 : A) + 1 ≠ 0) : False := by
  have key := fermion_braiding h
  have first : w.value (swapped schur plus e psi minus minus m) = w.value (root 0) :=
    w.same_sound (by cases schur <;> decide +kernel)
  have second : w.value (swapped schur e plus psi minus minus plus) = w.value (root 8) :=
    w.same_sound (by cases schur <;> decide +kernel)
  have third : w.value (swapped schur plus psi e minus plus m) = w.value (root 0) :=
    w.same_sound (by cases schur <;> decide +kernel)
  simp only [F, braid, first, second, third] at key
  have eight := w.eight
  simp only [root, Root.value] at key
  apply two
  grind

end Obstruction

end Canon.Crossed
