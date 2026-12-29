import Canon.LineForest

/-!
# From a scalar action to a sparse system of edges

Equations on generators suffice. A nontrivial loop kills a coefficient and
a chosen path constructs a nonzero formal solution whenever no such loop
exists. Over a field with a faithful character, this coincides with the
zero test in the coefficient quotient.
-/

namespace Canon.LineCheck

open Lean.Grind Composition Skeleton Chain Coefficients
open CycleSymmetry (Bij)

structure Cocycle {G X : Type} {K : Group G} (A : RightAction K X)
    (H : G → Prop) (P : Type) [IntModule P] where
  phase : X → G → P
  unit : ∀ x, phase x K.one = 0
  mul : ∀ x g h, H g → H h →
    phase x (K.mul g h) = phase x g + phase (A.act x g) h

namespace Cocycle
variable {G X P V R : Type} {K : Group G} {A : RightAction K X} {H : G → Prop}
    [IntModule P] (c : Cocycle A H P) {x y z : X} {g h : G}

def Obstructed (x : X) : Prop := ∃ g, Arrow A H x x g ∧ c.phase x g ≠ 0

theorem add (a : Arrow A H x y g) (b : Arrow A H y z h) :
    c.phase x (K.mul g h) = c.phase x g + c.phase y h := by
  rw [c.mul _ _ _ a.1 b.1, a.2]

theorem inverse (S : IsSubgroup K H) (a : Arrow A H x y g) :
    c.phase y (K.inv g) = -c.phase x g := by
  have t := c.add a (a.inv S)
  rw [K.mul_inv, c.unit] at t
  grind

theorem paths (S : IsSubgroup K H) (live : ¬ c.Obstructed x)
    (a : Arrow A H x y g) (b : Arrow A H x y h) :
    c.phase x g = c.phase x h := by
  have t : c.phase x (K.mul g (K.inv h)) = 0 := by
    exact Classical.byContradiction fun ne => live ⟨_, a.then S (b.inv S), ne⟩
  rw [c.add a (b.inv S), c.inverse S b] at t
  grind

variable [Zero V] (L : Scale P V)

def Equivariant (f : X → V) : Prop :=
  ∀ x g, H g → f (A.act x g) = L.act (c.phase x g) (f x)

theorem forced_iff (S : IsSubgroup K H) (x : X) :
    (∀ v, c.Equivariant (formal P) v → v x = 0) ↔ c.Obstructed x := by
  classical
  constructor
  · intro killed
    apply Classical.byContradiction
    intro live
    let Reach (y : X) := ∃ g, Arrow A H x y g
    let f (y : X) : Value P :=
      if w : Reach y then .unit (c.phase x w.choose) else .zero
    have eq {g : G} (y : X) (w : Reach y) (a : Arrow A H x y g) :
        f y = .unit (c.phase x g) := by
      simp only [f, dite_eq_left w]
      exact congrArg Value.unit (c.paths S live w.choose_spec a)
    have ok : c.Equivariant (formal P) f := by
      intro y h hh
      have b : Arrow A H y (A.act y h) h := ⟨hh,rfl⟩
      by_cases w : Reach y
      · have a := w.choose_spec
        have ab := a.then S b
        rw [eq y w a, eq _ ⟨_,ab⟩ ab, c.add a b]
        rfl
      · have no : ¬Reach (A.act y h) := fun ⟨_, a⟩ => w ⟨_,a.then S (b.inv S)⟩
        simp only [f, dite_eq_right no, dite_eq_right w]
        rfl
    have hx := killed f ok
    rw [eq _ ⟨_,Arrow.id S A x⟩ (Arrow.id S A x)] at hx
    contradiction
  · rintro ⟨h, p, ne⟩ v sol
    have eq := sol x h p.1
    rw [p.2] at eq
    exact ((formal P).separate _ 0 _ (eq.symm.trans ((formal P).one _).symm)).resolve_left ne

/-- A proof on generators extends to arbitrary words and their inverses. -/
theorem of_generators (S : IsSubgroup K H) {D : G → Prop}
    (inside : ∀ g, D g → H g) (spans : ∀ g, H g → Schreier.Closure K D g)
    {f : X → V} (eq : ∀ x g, D g → f (A.act x g) = L.act (c.phase x g) (f x)) :
    c.Equivariant L f := by
  intro x g hg
  have aux {a} (w : Schreier.Closure K D a) :
      H a ∧ ∀ y, f (A.act y a) = L.act (c.phase y a) (f y) := by
    induction w with
    | one => exact ⟨S.one, fun y => by rw [A.act_one, c.unit, L.one]⟩
    | gen h => exact ⟨inside _ h, fun y => eq y _ h⟩
    | mul _ _ i j =>
      exact ⟨S.mul i.1 j.1, fun y => by
        rw [← A.act_mul, j.2, i.2, c.mul _ _ _ i.1 j.1, L.add]⟩
    | @inv a _ i =>
      refine ⟨S.inv i.1, fun y => ?_⟩
      have u := i.2 (A.act y (K.inv a))
      rw [A.act_mul, K.inv_mul, A.act_one] at u
      rw [u, ← L.add, show ∀ a b : P, a+b = b+a by intros; grind,
        ← c.mul _ _ _ (S.inv i.1) i.1, K.inv_mul, c.unit, L.one]
  exact (aux (spans g hg)).2 x

variable {n : Nat} {b : Bij (Fin n) X} {E : Array (Edge n P)} {t : Forest n P}

/-- Every emitted edge is valid and there are at least the generator edges.
The producer is free to include redundant relations. -/
structure Presents (b : Bij (Fin n) X) (E : Array (Edge n P)) : Prop where
  sound : ∀ e ∈ E, ∃ g, Arrow A H (b e.src) (b e.dst) g ∧ e.shift = c.phase (b e.src) g
  spans : ∃ D : G → Prop, (∀ g, D g → H g) ∧ (∀ g, H g → Schreier.Closure K D g) ∧
    ∀ i g, D g → ∃ e ∈ E, e.src = i ∧ b e.dst = A.act (b i) g ∧ e.shift = c.phase (b i) g

/-- In particular, the full action table always presents the equations. -/
theorem table (sound : ∀ e ∈ E, ∃ g,
    Arrow A H (b e.src) (b e.dst) g ∧ e.shift = c.phase (b e.src) g)
    (all : ∀ i g, H g → ∃ e ∈ E,
      e.src = i ∧ b e.dst = A.act (b i) g ∧ e.shift = c.phase (b i) g) : c.Presents b E :=
  ⟨sound, H, fun _ => id, fun _ hg => .gen hg, all⟩

theorem solutions_iff (S : IsSubgroup K H) (p : c.Presents b E) (f : X → V) :
    Solutions L E (fun i => f (b i)) ↔ c.Equivariant L f := by
  constructor
  · intro sol
    obtain ⟨_, incl, spans, gen⟩ := p.spans
    apply c.of_generators L S incl spans
    intro x g hg
    obtain ⟨e, he, hi, act, weight⟩ := gen (b.inv x) g hg
    have eq := sol e he
    change f (b e.dst) = L.act e.shift (f (b e.src)) at eq
    rwa [hi, act, weight, b.right] at eq
  · intro ok e he
    obtain ⟨g, a, r⟩ := p.sound e he
    change f (b e.dst) = L.act e.shift (f (b e.src))
    rw [r, ← a.2, ok _ _ a.1]

theorem obstruction [DecidableEq P] (S : IsSubgroup K H) (p : c.Presents b E)
    (accepted : check E t) (i : Fin n) : normal t i = none ↔ c.Obstructed (b i) := by
  simp only [normal, ite_eq_right_iff, reduceCtorEq, imp_false]
  rw [← forced accepted, ← c.forced_iff S]
  constructor
  · intro h f eq
    exact h _ ((c.solutions_iff _ S p f).mpr eq)
  · intro h v sol
    have eq := h (fun x => v (b.inv x)) ((c.solutions_iff _ S p _).mp (by
      simp only [b.left]; exact sol))
    simpa only [b.left] using eq

variable [Field R] (χ : Character P R)

/-- Dual convention. If a transported coordinate satisfies y = χ(p) x,
the quotient of symbols identifies x with χ(-p) y. -/
def line : Line A H R where
  weight x g := χ.weight (-c.phase x g)
  unit x := by rw [c.unit, show -(0 : P) = 0 by grind, χ.one]
  mul x g h hg hh := by
    rw [c.mul _ _ _ hg hh, show ∀ a b : P, -(a+b) = -a + -b by intros; grind, χ.add]

theorem blocked (x : X) : (c.line χ).blocked x ↔ c.Obstructed x := by
  have iff (r : P) : χ.weight (-r) = 1 ↔ r = 0 := by
    constructor
    · intro hr
      have e := χ.faithful (hr.trans χ.one.symm)
      grind
    · intro hr
      rw [hr, show -(0 : P) = 0 by grind, χ.one]
  simp only [Line.blocked, line, Obstructed, Ne, iff]

theorem symbol [DecidableEq P] (S : IsSubgroup K H) (p : c.Presents b E)
    (accepted : check E t) (i : Fin n) (r : R) :
    (whole (c.line χ).equations).Equal [⟨b i, r⟩] [] ↔ normal t i = none ∨ r = 0 := by
  obtain ⟨T⟩ := has_section A S
  rw [Line.zero_iff _ T S, c.blocked, c.obstruction S p accepted]

end Cocycle

end Canon.LineCheck
