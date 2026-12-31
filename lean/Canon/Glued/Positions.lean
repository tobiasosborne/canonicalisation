import Canon.Glued.Boundary
import Canon.CurvatureCoefficients

/-!
# Relabelling the two pieces independently

Work on one fixed gluing. Hold the opposite piece still, so its slots
name the boundary legs of the moving piece. This encodes a labelled open
piece by a matching. It is essential that the *same* boundary names move
with the wires under every change of presentation.
-/

namespace Canon.Glued.Descent

open Composition Chain Skeleton Coefficients QuarticCheck Matching Quartic.Compact

variable {n : Nat} {C : Side n} {M : Matching n} {g h : Move n}

structure Supported (C : Side n) (g : Move n) : Prop where
  side : Preserves C g
  off : ∀ s, C (vertex s) = false → g s = s

theorem Supported.mul (a : Supported C g) (b : Supported C h) : Supported C (g.mul h) :=
  ⟨a.side.mul b.side, fun s hs => by rw [Move.mul_apply, b.off _ hs, a.off _ hs]⟩

theorem Supported.inv (a : Supported C g) : Supported C g.inv :=
  ⟨a.side.inv, fun s hs => g.inj (by rw [Move.apply_inv_apply, a.off _ hs])⟩

theorem Supported.unit (C : Side n) : Supported C (Move.one n) :=
  ⟨fun v => by simp, fun s _ => by simp⟩

theorem Supported.comm (a : Supported C g) (b : Supported (other C) h) : g.mul h = h.mul g := by
  refine Move.ext fun s => ?_
  rw [Move.mul_apply, Move.mul_apply]
  cases hs : C (vertex s)
  · have eq : Preserves C h := by simpa using b.side.other
    rw [a.off s hs, a.off _ ((eq.slot s).trans hs)]
  · rw [b.off s (by simp [other, hs]), b.off _ (by simp only [other, a.side.slot, hs]; rfl)]

/-- Fixing the encoded open piece is equivalent to membership in its
boundary kernel. There is no quotient by unnamed leg permutations here. -/
theorem supported_loop (a : Supported C g) : Maps g M M ↔ (kernel M C).Fix g := by
  refine ⟨fun e => kernel_iff.mpr ⟨piece_iff.mpr ⟨carry_iff.mp (carry_internal a.side e),
    a.off⟩, fun s hs => ?_⟩, fun h => (marked_iff.mp (kernel_marked h)).1⟩
  have t := e (M s)
  rw [a.off _ (mem_legs.mp hs).2, M.invol] at t
  exact t.symm

abbrev Relabel (C : Side n) := {g // Supported C g}

def group (C : Side n) : Group (Relabel C) where
  one := ⟨_, Supported.unit C⟩
  mul g h := ⟨_, h.property.mul g.property⟩
  inv g := ⟨_, g.property.inv⟩
  mul_assoc _ _ _ := Subtype.ext (Move.ext fun _ => by simp)
  one_mul _ := Subtype.ext (Move.ext fun _ => by simp)
  mul_one _ := Subtype.ext (Move.ext fun _ => by simp)
  inv_mul _ := Subtype.ext (Move.ext fun _ => by simp)
  mul_inv _ := Subtype.ext (Move.ext fun _ => by simp)

theorem all (C : Side n) : IsSubgroup (group C) (fun _ => True) :=
  ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩

abbrev Position (M : Matching n) (C : Side n) :=
  {N // ∃ g : Relabel C, act g.val M = N}

def base (M : Matching n) (C : Side n) : Position M C :=
  ⟨M, (group C).one, act_one M⟩

def action (M : Matching n) (C : Side n) : RightAction (group C) (Position M C) where
  act x g := ⟨act g.val x.val, by
    obtain ⟨h, e⟩ := x.property
    exact ⟨(group C).mul h g, (act_mul _ _ M).trans (congrArg (act g.val) e)⟩⟩
  act_one x := Subtype.ext (act_one x.val)
  act_mul x g h := Subtype.ext (act_mul h.val g.val x.val).symm

/-- A section exists on every side, with any chosen presentation as centre. -/
noncomputable def centreAt (x : Position M C) : Section (action M C) (fun _ => True) where
  rep _ := x
  path y := (group C).mul ((group C).inv (Classical.choose y.property)) (Classical.choose x.property)
  walk y := by
    have e := (maps_iff.mpr (Classical.choose_spec x.property)).mul
      (maps_iff.mpr (Classical.choose_spec y.property)).inv
    exact ⟨trivial, Subtype.ext (maps_iff.mp e)⟩
  same _ _ _ := rfl

/-- The matching obtained by gluing labelled pieces. The arbitrary choice
of a path here is immaterial by the next theorem. -/
noncomputable def join (x : Position M C) (y : Position M (other C)) :=
  act (Classical.choose x.property).val y.val

theorem join_eq (x : Position M C) (y : Position M (other C))
    (_a : Supported C g) (b : Supported (other C) h)
    (ex : act g M = x.val) (ey : act h M = y.val) :
    join x y = act (h.mul g) M := by
  let k := Classical.choose x.property
  have e : act k.val M = x.val := Classical.choose_spec x.property
  change act k.val y.val = _
  rw [← ey, ← act_mul, k.property.comm b, act_mul, e, act_mul, ex]

theorem join_base (M : Matching n) (C : Side n) :
    join (base M C) (base M (other C)) = M := by
  rw [join_eq _ _ (Supported.unit _) (Supported.unit _) (act_one _) (act_one _),
    act_mul, act_one, act_one]

/-- At every position the matching is exactly the two internal wirings
and the joining transported along the independent piece maps. -/
theorem join_slots (x : Position M C) (y : Position M (other C))
    (a : Supported C g) (b : Supported (other C) h)
    (ex : act g M = x.val) (ey : act h M = y.val) :
    (fun s => join x y s) = close (internal x.val C) (internal y.val (other C))
      (carry (h.mul g) (bridge M C)) := by
  have still {D : Side n} {u : Move n} (p : Supported (other D) u) :
      carry u (internal M D) = internal M D := by
    apply carry_iff.mpr
    have stays : Preserves D u := by simpa using p.side.other
    intro s
    cases hs : D (vertex s)
    · simp only [internal, stays.slot, hs, Bool.false_and, Bool.false_eq_true, ite_false]
    · rw [p.off s (by simp [other, hs])]
      have active : D (vertex (internal M D s)) = true := by
        cases ht : D (vertex (M s)) <;> simp [internal, hs, ht]
      rw [p.off _ (by simp [other, active])]
  have l : carry (h.mul g) (internal M C) = internal x.val C := by
    rw [← a.comm b]
    change (onWirings n).act _ ((moves n).mul h g) = _
    rw [← (onWirings n).act_mul]
    change carry g (carry h _) = _
    rw [still b, carry_internal a.side (maps_iff.mpr ex)]
  have r : carry (h.mul g) (internal M (other C)) = internal y.val (other C) := by
    change (onWirings n).act _ ((moves n).mul g h) = _
    rw [← (onWirings n).act_mul]
    change carry h (carry g _) = _
    rw [still (D := other C) (by simpa using a), carry_internal b.side (maps_iff.mpr ey)]
  rw [join_eq x y a b ex ey, ← l, ← r, ← carry_close, close_split]
  exact (carry_iff.mpr (maps_act _ _)).symm

theorem join_left (x : Position M C) (y : Position M (other C)) (u : Relabel C) :
    join ((action M C).act x u) y = act u.val (join x y) := by
  obtain ⟨g, ex⟩ := x.property
  obtain ⟨h, ey⟩ := y.property
  rw [join_eq x y g.property h.property ex ey, join_eq _ y (u.property.mul g.property)
    h.property ((act_mul _ _ M).trans (congrArg (act u.val) ex)) ey, act_mul, act_mul,
    act_mul, ← act_mul h.val, ← u.property.comm h.property, act_mul]

theorem join_right (x : Position M C) (y : Position M (other C)) (u : Relabel (other C)) :
    join x ((action M (other C)).act y u) = act u.val (join x y) := by
  obtain ⟨g, ex⟩ := x.property
  obtain ⟨h, ey⟩ := y.property
  rw [join_eq x y g.property h.property ex ey, join_eq x _ g.property (u.property.mul h.property)
    ex ((act_mul _ _ M).trans (congrArg (act u.val) ey)), act_mul, act_mul, act_mul]

/-- A fixed opposite term supplies an equivariant map of positions. Check
the local equations and the transport square separately. -/
theorem map_rule {H : Move n → Prop}
    {F : Fibres (action M C) (fun _ => True)} {G : Fibres (Curvature.action n) H}
    (E : Equations F) (D : Equations G)
    (f : Position M C → Matching n) (w : ∀ x, F.fibre x → G.fibre (f x))
    (localEq : ∀ x a b, (E.atObj x).rule a b →
      (D.atObj (f x)).Equal (a.map (w x)) (b.map (w x)))
    (transport : ∀ x y (g : Relabel C) (p : Arrow (action M C) (fun _ => True) x y g),
      ∃ q : Arrow (Curvature.action n) H (f x) (f y) g.val,
      ∀ a, G.carry q (w x a) = w y (F.carry p a))
    (a b : List (Term F)) (e : (Coefficients.whole E).rule a b) :
    (Coefficients.whole D).Equal (a.map fun t : Term F => (⟨f t.1, w t.1 t.2⟩ : Term G))
      (b.map fun t : Term F => (⟨f t.1, w t.1 t.2⟩ : Term G)) := by
  cases e with
  | within x a b r =>
    have lifted := (localEq x a b r).map (Q := Coefficients.whole D)
      (fun z => ⟨f x, z⟩) (fun u v h => .rule (Rule.within (E := D) (x := id) (f x) u v h))
    simpa only [List.map_map, Function.comp_def] using lifted
  | carry a b r =>
    obtain ⟨g, p, eq⟩ := r
    obtain ⟨q, h⟩ := transport _ _ g p
    exact .rule (Rule.carry (E := D) (x := id) _ _ ⟨g.val, q,
      (h a.2).trans (congrArg (w b.1) eq)⟩)

private theorem flatten {I J : Type} (f : I → J) (l : List I) :
    l.flatMap (fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons, ih, List.singleton_append, List.map_cons]

/-- Each pair of generators produces just one weighted contraction. -/
def singleton {L R O : Type} {P : Presentation L} {Q : Presentation R} {D : Presentation O}
    (f : L → R → O)
    (left : ∀ y a b, P.rule a b → D.Equal (a.map (fun x => f x y)) (b.map (fun x => f x y)))
    (right : ∀ x a b, Q.rule a b → D.Equal (a.map (f x)) (b.map (f x))) :
    Presentation.Pairing P Q D where
  eval x y := [f x y]
  left y a b e := by simpa only [flatten (fun x => f x y)] using left y a b e
  right x a b e := by simpa only [flatten (f x)] using right x a b e

end Canon.Glued.Descent
