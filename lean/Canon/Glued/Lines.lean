import Canon.Glued.Positions

/-! # Scalar and signed gluing on the labelled piece orbits -/

namespace Canon.Glued.Descent

open Composition Chain Skeleton Coefficients QuarticCheck Matching Quartic.Compact Lean.Grind

variable {n : Nat} {C D : Side n} {M : Matching n}

/-- The chosen output arrows can forget the cut or preserve it. -/
structure Reading (C : Side n) where
  allowed : Move n → Prop
  subgroup : IsSubgroup (Curvature.group n) allowed
  includes : ∀ g, Preserves C g → allowed g
  bit : Move n → Bool
  character : Character allowed bit

namespace Reading

def unmarked (C : Side n) (χ : Move n → Bool) (law : ∀ g h, χ (g.mul h) = (χ g ^^ χ h)) :
    Reading C :=
  ⟨fun _ => True, Curvature.all_moves n, fun _ _ => trivial, χ, fun g h _ => law g h⟩

def scalar (C : Side n) := unmarked C (fun _ => false) (fun _ _ => rfl)
def alternating (C : Side n) := unmarked C parity parity_mul
def exchanging (C : Side n) := unmarked C exchange exchange_mul

def atCut (C : Side n) (χ : Move n → Bool) (law : Character (Preserves C) χ) : Reading C :=
  ⟨Preserves C, ⟨fun v => by simp [Curvature.group], fun a b => b.mul a, fun a => a.inv⟩,
    fun _ e => e, χ, law⟩

def markedAlternating (C : Side n) := atCut C parity (fun _ _ _ => parity_mul _ _)
def markedExchange (C : Side n) := atCut C exchange (fun _ _ _ => exchange_mul _ _)
def mixed (C : Side n) := atCut C (selected C) fun _ _ h => by
  rw [selected_mul, moveSide_iff.mpr h]

variable (R : Reading C)

private theorem unit : R.bit (Move.one n) = false := by
  have e := R.character (Move.one n) (Move.one n) R.subgroup.one
  rw [show (Move.one n).mul (Move.one n) = Move.one n from Move.ext fun _ => by simp,
    Bool.xor_self] at e
  exact e

def closed : Line (Curvature.action n) R.allowed Rat where
  weight _ g := flip (R.bit g) 1
  unit _ := by change flip (R.bit (Move.one n)) (1 : Rat) = 1; rw [R.unit, flip_false]
  mul _ g h hg _ := by
    change flip (R.bit (h.mul g)) (1 : Rat) = _
    rw [R.character _ _ hg]
    cases R.bit g <;> cases R.bit h <;> simp [Quartic.Compact.flip] <;> grind

def side (M : Matching n) (D : Side n) (ok : ∀ g : Relabel D, R.allowed g.val) :
    Line (action M D) (fun _ => True) Rat where
  weight _ g := flip (R.bit g.val) 1
  unit _ := by change flip (R.bit (Move.one n)) (1 : Rat) = 1; rw [R.unit, flip_false]
  mul _ g h _ _ := by
    change flip (R.bit (h.val.mul g.val)) (1 : Rat) = _
    rw [R.character _ _ (ok g)]
    cases R.bit g.val <;> cases R.bit h.val <;> simp [Quartic.Compact.flip] <;> grind

def left (M : Matching n) := R.side M C fun g => R.includes _ g.property.side
def right (M : Matching n) := R.side M (other C) fun g =>
  R.includes _ (by simpa using g.property.side.other)

theorem side_rule (ok : ∀ g : Relabel D, R.allowed g.val) (f : Position M D → Matching n)
    (equiv : ∀ x g, f ((action M D).act x g) = act g.val (f x)) (r : Rat)
    (a b : List (Term (R.side M D ok).fibres))
    (e : (Coefficients.whole (R.side M D ok).equations).rule a b) :
    (Coefficients.whole R.closed.equations).Equal
      (a.map fun t => ⟨f t.1, r * t.2⟩) (b.map fun t => ⟨f t.1, r * t.2⟩) := by
  refine map_rule _ _ f (fun _ z => r * z) ?_ ?_ a b e
  · intro _ u v h
    apply Presentation.Equal.rule
    change read (id : Rat → Rat) u = read id v at h
    change read (id : Rat → Rat) (u.map (r * ·)) = read id (v.map (r * ·))
    rw [read_map, read_map]
    change read (fun t => r * id t) u = read (fun t => r * id t) v
    rw [read_scale, read_scale, h]
  · intro x y g p
    refine ⟨⟨ok g, by rw [← p.2]; exact (equiv _ _).symm⟩, fun z => ?_⟩
    change flip (R.bit g.val) (1 : Rat) * (r * z) = r * (flip (R.bit g.val) 1 * z)
    grind

/-- Multiply weights and join the labelled positions. -/
noncomputable def pairing (M : Matching n) :
    Presentation.Pairing (Coefficients.whole (R.left M).equations)
      (Coefficients.whole (R.right M).equations) (Coefficients.whole R.closed.equations) := by
  refine singleton (fun x y => ⟨join x.1 y.1, x.2 * y.2⟩) ?_ ?_
  · intro y a b e
    have h := R.side_rule (fun g : Relabel C => R.includes _ g.property.side)
      (fun x => join x y.1) (fun x g => join_left x y.1 g) y.2 a b e
    simpa only [Rat.mul_comm y.2] using h
  · exact fun x => R.side_rule
      (fun g : Relabel (other C) => R.includes _ (by simpa using g.property.side.other))
      (join x.1) (join_right x.1) x.2

/-- This covers the trivial scalar character, all four uniform signs
and the marked left-only character. The last cannot erase the cut. -/
theorem commutes (L : Section (action M C) (fun _ => True))
    (P : Section (action M (other C)) (fun _ => True))
    (T : Section (Curvature.action n) R.allowed)
    (x : (Coefficients.whole (R.left M).equations).Space)
    (y : (Coefficients.whole (R.right M).equations).Space) :
    (glue _ L _ P _ T (R.pairing M) R.subgroup).apply
        (restrict _ L (all C) x) (restrict _ P (all (other C)) y) =
      restrict _ T R.subgroup ((R.pairing M).apply x y) :=
  glue_commutes _ L _ P _ T (R.pairing M) (all C) (all _) R.subgroup x y

theorem blocked_iff (M : Matching n) :
    R.closed.blocked M ↔ ∃ g, R.allowed g ∧ Maps g M M ∧ R.bit g = true := by
  have neg (g) : R.closed.weight M g ≠ 1 ↔ R.bit g = true := by
    change flip (R.bit g) (1 : Rat) ≠ 1 ↔ _
    cases R.bit g <;> decide
  simp only [Line.blocked, Arrow, neg, maps_iff, and_assoc]
  rfl

/-- Reducing the two unit-weight pieces and joining gives the class of
the original matching. This formulation needs no ambient atlas section. -/
theorem original (L : Section (action M C) (fun _ => True))
    (P : Section (action M (other C)) (fun _ => True)) :
    let A := (R.left M).equations
    let B := (R.right M).equations
    let x := (Coefficients.whole A).classOf [⟨base M C, 1⟩]
    let y := (Coefficients.whole B).classOf [⟨base M (other C), 1⟩]
    (R.pairing M).apply (includeSites A L (restrict A L (all C) x))
      (includeSites B P (restrict B P (all _) y)) =
    (Coefficients.whole R.closed.equations).classOf [⟨M, 1⟩] := by
  dsimp only
  rw [include_restrict, include_restrict]
  change (Coefficients.whole R.closed.equations).classOf
    [⟨join (base M C) (base M (other C)), (1 : Rat) * 1⟩] = _
  rw [join_base, Rat.mul_one]

theorem blocked_side (M : Matching n) (ok : ∀ g : Relabel D, R.allowed g.val) :
    (R.side M D ok).blocked (base M D) ↔ ∃ g, (kernel M D).Fix g ∧ R.bit g = true := by
  have neg (g : Relabel D) :
      (R.side M D ok).weight (base M D) g ≠ 1 ↔ R.bit g.val = true := by
    change flip (R.bit g.val) (1 : Rat) ≠ 1 ↔ _
    cases R.bit g.val <;> decide
  constructor
  · rintro ⟨g, ⟨_, e⟩, h⟩
    exact ⟨_, (supported_loop g.property).mp (maps_iff.mpr (congrArg Subtype.val e)),
      (neg g).mp h⟩
  · rintro ⟨g, k, h⟩
    have piece := (kernel_iff.mp k).1
    let a : Relabel D := ⟨g, side_of_piece piece, external_fixed piece⟩
    exact ⟨a, ⟨trivial, Subtype.ext (maps_iff.mp ((supported_loop a.property).mpr k))⟩,
      (neg a).mpr h⟩

/-- All five obstruction tests coincide with the corresponding fields of
an accepted claim. The two marked uniform characters keep the same bit. -/
theorem checked {x : Input} {r : Claim n} (v : Verified x C r) :
    ((alternating C).closed.blocked r.input ↔ r.signs.alternating = .zero) ∧
    ((exchanging C).closed.blocked r.input ↔ r.signs.exchange = .zero) ∧
    ((markedAlternating C).closed.blocked r.input ↔ r.signs.markedAlternating = .zero) ∧
    ((markedExchange C).closed.blocked r.input ↔ r.signs.markedExchange = .zero) ∧
    ((mixed C).closed.blocked r.input ↔ r.signs.mixed = .zero) := by
  simp only [blocked_iff, v.signs.alternating.zero, v.signs.exchange.zero,
    v.signs.markedAlternating.zero, v.signs.markedExchange.zero, v.signs.mixed.zero,
    whole_iff, marked_iff, alternating, exchanging, markedAlternating, markedExchange,
    mixed, unmarked, atCut, true_and, and_assoc, and_left_comm]

/-- The coefficient of the reported representative. Zero means forced
cancellation. A surviving minus sign keeps its own value. -/
def coefficient : Sign → Rat
  | .positive => 1
  | .negative => -1
  | .zero => 0

/-- The class of the input is the reported multiple of the representative,
and no other multiple unless both classes vanish. -/
theorem reported {N : Matching n} {H : Move n → Prop} {t : Move n} {s : Sign}
    (h : Signed H t R.bit s) (stab : ∀ a, H a ↔ R.allowed a ∧ Maps a M M)
    (ok : R.allowed t) (path : Maps t M N) (q : Rat) :
    (Coefficients.whole R.closed.equations).Equal [⟨M, 1⟩] [⟨N, q⟩] ↔
      s = .zero ∨ q = coefficient s := by
  obtain ⟨T⟩ := has_section (Curvature.action n) R.subgroup
  have zero : R.closed.blocked M ↔ s = .zero := by
    rw [blocked_iff, h.zero]
    simp only [stab, and_assoc]
  have here : s.allows (R.bit t) = true := (h.allows _).mpr
    ⟨Move.one n, (stab _).mpr ⟨R.subgroup.one, maps_iff.mpr (act_one M)⟩, by
      rw [show t.mul (Move.one n) = t from Move.ext fun _ => by simp]⟩
  rw [R.closed.transport T R.subgroup (x := M) (y := N) ⟨ok, maps_iff.mp path⟩ 1 q, zero]
  change _ ∨ flip (R.bit t) (1 : Rat) * 1 = q ↔ _
  rw [Rat.mul_one, eq_comm (b := q)]
  cases s <;> cases b : R.bit t <;> simp_all [Sign.allows, coefficient, Quartic.Compact.flip]

/-- Reduce each piece, join and reduce again. For an accepted claim the result
is the reported sign times the reported representative, or zero. A marked
reading needs a transport that returns the cut to its own place. -/
theorem composed {x : Input} {r : Claim n} (v : Verified x C r)
    (L : Section (action r.input C) (fun _ => True))
    (P : Section (action r.input (other C)) (fun _ => True)) (q : Rat) :
    let reduced (R : Reading C) := (R.pairing r.input).apply
      (includeSites _ L (restrict _ L (all C)
        ((Coefficients.whole (R.left r.input).equations).classOf [⟨base r.input C, 1⟩])))
      (includeSites _ P (restrict _ P (all _)
        ((Coefficients.whole (R.right r.input).equations).classOf [⟨base r.input (other C), 1⟩])))
    let is (R : Reading C) (s : Sign) := reduced R =
      (Coefficients.whole R.closed.equations).classOf [⟨r.rep, q⟩] ↔ s = .zero ∨ q = coefficient s
    is (alternating C) r.signs.alternating ∧ is (exchanging C) r.signs.exchange ∧
    (Preserves C r.transport → is (markedAlternating C) r.signs.markedAlternating ∧
      is (markedExchange C) r.signs.markedExchange ∧ is (mixed C) r.signs.mixed) := by
  have full (a : Move n) : (whole r.input).Fix a ↔ True ∧ Maps a r.input r.input := by
    rw [whole_iff, true_and]
  have cut (a : Move n) : (marked r.input C).Fix a ↔ Preserves C a ∧ Maps a r.input r.input :=
    marked_iff.trans and_comm
  dsimp only
  simp only [original, Presentation.class_eq]
  exact ⟨reported _ v.signs.alternating full trivial v.path q,
    reported _ v.signs.exchange full trivial v.path q, fun ok =>
    ⟨reported _ v.signs.markedAlternating cut ok v.path q,
      reported _ v.signs.markedExchange cut ok v.path q, reported _ v.signs.mixed cut ok v.path q⟩⟩

end Reading
end Canon.Glued.Descent
