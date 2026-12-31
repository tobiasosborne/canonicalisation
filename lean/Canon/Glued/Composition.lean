import Canon.Glued.Lines

/-!
# Curvature composition on a fixed attachment

The two pieces have independent labelled orbits. A split outside a piece
is just padding. Do not impose a three-term identity at a padding vertex.
-/

namespace Canon.Glued.Descent.Bianchi

open Skeleton Coefficients QuarticCheck Matching Quartic.Compact Lean.Grind
open Coefficients.Curvature (Spin Weighted move)

variable {n : Nat} {C : Side n} {M : Matching n} {g : Move n}

/-- The same signed action as the closed curvature system, restricted to
the supported moves. -/
abbrev fibres (M : Matching n) (C : Side n) : Fibres (action M C) (fun _ => True) where
  fibre _ := Weighted n
  carry {_ _ g} _ := move g.val
  id _ _ r := by change move (Move.one n) r = r; simp [move, parity_one, Move.carry_one]
  comp {_ _ _ g h} _ _ _ r := by
    change move (h.val.mul g.val) r = move h.val (move g.val r)
    simp only [move, parity_mul, Quartic.Compact.flip_flip, Move.carry_mul]

inductive Local (C : Side n) : List (Weighted n) → List (Weighted n) → Prop
  | zero (x : Spin n) : Local C [(0, x)] []
  | add (x : Spin n) (a b : Rat) : Local C [(a,x), (b,x)] [(a+b,x)]
  | pad (x y : Spin n) (r : Rat) (eq : ∀ v, C v = true → x v = y v) :
      Local C [(r,x)] [(r,y)]
  | cycle (v : Fin n) (active : C v = true) (x : Spin n) (r : Rat) (a b c : Fin 3)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      Local C [(r, put x v a), (r, put x v b), (r, put x v c)] []

theorem moved (p : Supported C g) {a b : List (Weighted n)} (e : Local C a b) :
    Local C (a.map (move g)) (b.map (move g)) := by
  cases e with
  | zero x => simpa [move, flip_zero] using Local.zero (C := C) (g.carry x)
  | add x a b =>
    simpa [move, flip_add] using Local.add (C := C) (g.carry x) (flip (parity g) a) (flip (parity g) b)
  | pad x y r eq =>
    refine .pad _ _ _ fun v hv => ?_
    change g.carry x v = g.carry y v
    rw [Move.carry, Move.carry, eq _ ((p.side.inv v).trans hv)]
  | cycle v active x r a b c ab ac bc =>
    simp only [List.map_cons, List.map_nil, move, Curvature.carry_put]
    have inj := Curvature.turn_injective g v
    exact .cycle _ ((p.side v).trans active) _ _ _ _ _
      (fun h => ab (inj h)) (fun h => ac (inj h)) (fun h => bc (inj h))

def equations (M : Matching n) (C : Side n) : Equations (fibres M C) where
  atObj _ := ⟨Local C⟩
  equivariant {_ _ g} _ _ _ h := moved g.property h

def splice (C : Side n) (x y : Spin n) : Spin n := fun v => if C v then x v else y v

theorem splice_other (C : Side n) (x y : Spin n) : splice (other C) y x = splice C x y := by
  funext v
  cases h : C v <;> simp [splice, other, h]

theorem splice_put (x y : Spin n) {v : Fin n} (active : C v = true) (a : Fin 3) :
    splice C (put x v a) y = put (splice C x y) v a := by
  funext u
  by_cases e : u = v
  · simp [e, splice, put, active]
  · simp [splice, put, e]

theorem splice_carry (p : Supported C g) (x y : Spin n) :
    g.carry (splice C x y) = splice C (g.carry x) y := by
  funext w
  rw [← g.on_on_inv w]
  generalize g.inv.on w = v
  rw [Move.carry_on, splice, splice, p.side, Move.carry_on]
  cases h : C v
  · have off (i : Fin 4) : g (slot v i) = slot v i := p.off _ (by rwa [vertex_slot])
    have eq : g.on v = v := by rw [Move.on, off, vertex_slot]
    have turn : g.turn v = (Move.one n).turn v := by
      funext a
      simp only [Move.turn, Move.inside, off, Move.one_apply]
    simp [eq, turn, Move.turn_one]
  · rfl

/-- Each defining equation with a fixed opposite coefficient is derivable
in the closed system. This includes padding independence and cyclic Bianchi. -/
theorem local_rule (z : Weighted n) {a b : List (Weighted n)} (e : Local C a b) :
    let w := fun u : Weighted n => (u.1 * z.1, splice C u.2 z.2)
    (Presentation.mk Curvature.Local).Equal (a.map w) (b.map w) := by
  cases e with
  | zero x =>
    simp only [List.map_cons, List.map_nil, Rat.zero_mul]
    exact .rule (.zero _)
  | add x a b =>
    simp only [List.map_cons, List.map_nil, Rat.add_mul]
    exact .rule (.add _ _ _)
  | pad x y r eq =>
    have same : splice C x z.2 = splice C y z.2 := by
      funext v
      rw [splice, splice]
      split
      · exact eq v (by assumption)
      · rfl
    simp only [List.map_cons, List.map_nil, same]
    exact .refl _ _
  | cycle v active x r a b c ab ac bc =>
    simp only [List.map_cons, List.map_nil, splice_put _ _ active]
    exact .rule (.cycle _ _ _ _ _ _ ab ac bc)

theorem side_rule (f : Position M C → Matching n)
    (equiv : ∀ x g, f ((action M C).act x g) = act g.val (f x)) (z : Weighted n)
    (a b : List (Term (fibres M C)))
    (e : (Coefficients.whole (equations M C)).rule a b) :
    let sendOne := fun t : Term (fibres M C) =>
      (⟨f t.1, t.2.1 * z.1, splice C t.2.2 z.2⟩ : Term (Curvature.fibres n))
    (Coefficients.whole (Curvature.equations n)).Equal (a.map sendOne) (b.map sendOne) := by
  refine map_rule (equations M C) (Curvature.equations n) f
    (fun _ u => (u.1 * z.1, splice C u.2 z.2)) (fun _ _ _ h => local_rule z h) ?_ a b e
  intro x y g p
  refine ⟨⟨trivial, by rw [← p.2]; exact (equiv _ _).symm⟩, fun u => ?_⟩
  exact Prod.ext (flip_mul _ _ _) (splice_carry g.property _ _)

noncomputable def pairing (M : Matching n) (C : Side n) :
    Presentation.Pairing (Coefficients.whole (equations M C))
      (Coefficients.whole (equations M (other C))) (Coefficients.whole (Curvature.equations n)) := by
  refine singleton (fun x y => ⟨join x.1 y.1, x.2.1 * y.2.1, splice C x.2.2 y.2.2⟩) ?_ ?_
  · exact fun y => side_rule (fun x => join x y.1) (fun x => join_left x y.1) y.2
  · intro x a b e
    simpa only [splice_other, Rat.mul_comm _ x.2.1] using
      side_rule (join x.1) (join_right x.1) x.2 a b e

theorem commutes (L : Section (action M C) (fun _ => True))
    (P : Section (action M (other C)) (fun _ => True))
    (T : Section (Curvature.action n) (fun _ => True))
    (x : (Coefficients.whole (equations M C)).Space)
    (y : (Coefficients.whole (equations M (other C))).Space) :
    (glue _ L _ P _ T (pairing M C) (Curvature.all_moves n)).apply
        (restrict _ L (all C) x) (restrict _ P (all (other C)) y) =
      restrict _ T (Curvature.all_moves n) ((pairing M C).apply x y) :=
  glue_commutes _ L _ P _ T (pairing M C) (all C) (all _) (Curvature.all_moves n) x y

end Canon.Glued.Descent.Bianchi
