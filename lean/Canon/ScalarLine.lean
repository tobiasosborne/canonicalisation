import Canon.Coefficients

/-!
# Scalar local systems

The contribution of one representative is a line if every loop has
trivial holonomy, and zero otherwise. This is a calculation with finite
sums in the coefficient quotient, including the converse for survivors.
-/

namespace Canon.Coefficients

open Composition Chain Skeleton Lean.Grind

universe u v w

section Readout

variable {I : Type u} {R : Type v} [Field R]

/-- An additive readout of weighted terms. -/
def read (f : I → R) : List I → R
  | [] => 0
  | i :: l => f i + read f l

theorem read_append (f : I → R) (a b) : read f (a ++ b) = read f a + read f b := by
  induction a with
  | nil => simp only [List.nil_append, read]; grind
  | cons _ _ ih => simp only [List.cons_append, read, ih]; grind

theorem read_perm (f : I → R) {a b} (e : List.Perm a b) : read f a = read f b := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [read, ih]
  | swap _ _ _ => simp only [read]; grind
  | trans _ _ left right => exact left.trans right

theorem read_equal {P : Presentation I} (f : I → R)
    (ok : ∀ a b, P.rule a b → read f a = read f b) {a b} (e : P.Equal a b) :
    read f a = read f b := by
  induction e with
  | rule h => exact ok _ _ h
  | perm h => exact read_perm f h
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | add _ _ left right => rw [read_append, read_append, left, right]

theorem read_map {J : Type w} (f : J → R) (g : I → J) (a) :
    read f (a.map g) = read (f ∘ g) a := by
  induction a with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, read, read, ih]; rfl

theorem read_scale (f : I → R) (r : R) (a) :
    read (fun i => r * f i) a = r * read f a := by
  induction a with
  | nil => simp only [read]; grind
  | cons _ _ ih => rw [read, read, ih]; grind

end Readout

variable {G : Type u} {X : Type v} {K : Group G}
  {A : RightAction K X} {H : G → Prop} {R : Type w} [Field R]

/-- A multiplicative character of the action groupoid. The value
may depend on the source as well as the group element. -/
structure Line (A : RightAction K X) (H : G → Prop) (R : Type w) [Field R] where
  weight : X → G → R
  unit : ∀ x, weight x K.one = 1
  mul : ∀ x g h, H g → H h →
    weight x (K.mul g h) = weight x g * weight (A.act x g) h

namespace Line
variable (L : Line A H R)

abbrev fibres : Fibres A H where
  fibre _ := R
  carry {x _ g} _ r := L.weight x g * r
  id _ x r := by change L.weight x K.one * r = r; rw [L.unit]; grind
  comp {x y z g h} _ a b r := by
    change L.weight x (K.mul g h) * r = L.weight y h * (L.weight x g * r)
    rw [L.mul x g h a.1 b.1, a.2]
    grind

def equations : Equations L.fibres where
  atObj _ := ⟨fun a b => read (id : R → R) a = read id b⟩
  equivariant {x y g} _ a b e := by
    change read (id : R → R) a = read id b at e
    change read (id : R → R) (a.map (fun r => L.weight x g * r)) =
      read id (b.map (fun r => L.weight x g * r))
    rw [read_map, read_map]
    change read (fun r => L.weight x g * id r) a = read (fun r => L.weight x g * id r) b
    rw [read_scale, read_scale, e]

/-- Vanishing obstruction in the field of the actual calculation. -/
def blocked (x : X) : Prop := ∃ g, Arrow A H x x g ∧ L.weight x g ≠ 1

variable (T : Section A H) (c : Site T)

theorem survive (ok : ¬L.blocked c.val) (a b : List R) :
    (block L.equations T c).Equal a b ↔ read id a = read id b := by
  constructor
  · intro e
    refine read_equal (P := block L.equations T c) id ?_ e
    rintro u v (h | ⟨s,t,rfl,rfl,g,p,h⟩)
    · exact h
    · change L.weight c.val g * s = t at h
      have one : L.weight c.val g = 1 := by
        apply Classical.byContradiction
        intro bad
        exact ok ⟨g, p, bad⟩
      change s + 0 = t + 0
      grind
  · exact fun h => .rule (.inl h)

theorem kill (bad : L.blocked c.val) (a : List R) :
    (block L.equations T c).Equal a [] := by
  obtain ⟨g, p, e⟩ := bad
  let r := L.weight c.val g
  let s := read id a
  let d := s / (1 - r)
  have ne : 1 - r ≠ 0 := by unfold r; grind
  have eq : d * (1 - r) = s := Field.div_mul_cancel ne
  have h : (block L.equations T c).Equal [d] [r * d] :=
    .rule (.inr ⟨_, _, rfl, rfl, g, p, rfl⟩)
  refine .trans (b := [d, -(r * d)]) (.rule (.inl ?_))
    (.trans (.add h (.refl _ [-(r * d)])) (.rule (.inl ?_)))
  · change s = d + (-(r * d) + 0)
    grind
  · change r * d + (-(r * d) + 0) = 0
    grind

theorem block_iff (a b : List R) :
    (block L.equations T c).Equal a b ↔ L.blocked c.val ∨ read id a = read id b := by
  by_cases h : L.blocked c.val
  · exact iff_of_true ((L.kill T c h a).trans (L.kill T c h b).symm) (.inl h)
  · rw [L.survive T c h, or_iff_right h]

theorem weight_inv (S : IsSubgroup K H) {x y : X} {g : G} (t : Arrow A H x y g) :
    L.weight x g * L.weight y (K.inv g) = 1 := by
  have eq := L.mul x g (K.inv g) t.1 (S.inv t.1)
  rwa [K.mul_inv, L.unit, t.2, eq_comm] at eq

theorem conjugate (S : IsSubgroup K H) {x y : X} {g h : G}
    (t : Arrow A H x y g) (p : Arrow A H x x h) :
    L.weight y (normalise K g h g) = L.weight x h := by
  have i := t.inv S
  have a := i.then S p
  rw [normalise, L.mul y _ g a.1 t.1, L.mul y _ h i.1 p.1, i.2, a.2]
  have := L.weight_inv S t
  grind

theorem blocked_move (S : IsSubgroup K H) {x y : X} {g : G}
    (t : Arrow A H x y g) (e : L.blocked x) : L.blocked y := by
  obtain ⟨h, p, ne⟩ := e
  exact ⟨_, ((t.inv S).then S p).then S t, (L.conjugate S t p).symm ▸ ne⟩

/-- Scalar summation after transport, before testing the loop weight. -/
def sumAt [DecidableEq (Site T)] (a : List (Term L.fibres)) : R :=
  read id ((a.map (send T)).flatMap (pick T c))

theorem equal_iff [DecidableEq (Site T)] (S : IsSubgroup K H) (a b : List (Term L.fibres)) :
    (whole L.equations).Equal a b ↔
      ∀ d : Site T, L.blocked d.val ∨ L.sumAt T d a = L.sumAt T d b := by
  rw [coordinate_iff L.equations T S]
  exact forall_congr' fun d => L.block_iff T d _ _

/-- Complete test for vanishing of one weighted generator. -/
theorem zero_iff (T : Section A H) (S : IsSubgroup K H) (x : X) (r : R) :
    (whole L.equations).Equal [⟨x, r⟩] [] ↔ L.blocked x ∨ r = 0 := by
  classical
  rw [L.equal_iff T S]
  constructor
  · intro h
    rcases h (centre T x) with bad | empty
    · exact .inl (L.blocked_move S ((T.walk x).inv S) bad)
    · have h' : L.weight x (T.path x) * r + 0 = 0 := by
        simpa [sumAt, send, pick, read, fibres] using empty
      have := L.weight_inv S (T.walk x)
      right
      grind
  · intro h d
    by_cases hd : centre T x = d
    · subst d
      rcases h with bad | rfl
      · exact .inl (L.blocked_move S (T.walk x) bad)
      · right
        simp [sumAt, send, pick, read, fibres]
        grind
    · right
      simp [sumAt, send, pick, hd, read]

/-- At a surviving object, the weight of a generator is recoverable. -/
theorem faithful (T : Section A H) (S : IsSubgroup K H) (x : X) (r s : R) :
    (whole L.equations).Equal [⟨x, r⟩] [⟨x, s⟩] ↔ L.blocked x ∨ r = s := by
  constructor
  · classical
    intro e
    rcases (L.equal_iff T S _ _).mp e (centre T x) with bad | same
    · exact .inl (L.blocked_move S ((T.walk x).inv S) bad)
    · have h : L.weight x (T.path x) * r + 0 = L.weight x (T.path x) * s + 0 := by
        simpa [sumAt, send, pick, read, fibres] using same
      have := L.weight_inv S (T.walk x)
      right
      grind
  · rintro (bad | rfl)
    · exact ((L.zero_iff T S x r).mpr (.inl bad)).trans
        ((L.zero_iff T S x s).mpr (.inl bad)).symm
    · exact .refl _ _

theorem transport (T : Section A H) (S : IsSubgroup K H) {x y : X} {g : G}
    (p : Arrow A H x y g) (r s : R) :
    (whole L.equations).Equal [⟨x, r⟩] [⟨y, s⟩] ↔ L.blocked x ∨ L.weight x g * r = s := by
  have move : (whole L.equations).Equal [⟨x, r⟩] [⟨y, L.weight x g * r⟩] :=
    .rule (Rule.carry (E := L.equations) (x := id) _ _ ⟨g, p, rfl⟩)
  constructor
  · intro h
    exact Or.imp (L.blocked_move S (p.inv S)) id
      ((L.faithful T S _ _ _).mp (move.symm.trans h))
  · intro h
    exact move.trans ((L.faithful T S _ _ _).mpr (Or.imp (L.blocked_move S p) id h))

end Line

/-- For semantic statements about a single certified input, no global
minimum oracle is necessary. A section exists by choosing representatives
and then a walk for each source. -/
theorem has_section (A : RightAction K X) (S : IsSubgroup K H) : Nonempty (Section A H) := by
  let s : Setoid X := {
    r := fun x y => ∃ g, Arrow A H x y g
    iseqv := {
      refl := fun x => ⟨_, Arrow.id S A x⟩
      symm := fun ⟨_, a⟩ => ⟨_, a.inv S⟩
      trans := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.then S b⟩
    }
  }
  let choose (q : Quotient s) := Classical.choose (Quotient.exists_rep q)
  let c (x : X) := choose (Quotient.mk s x)
  have ex (x : X) : ∃ g, Arrow A H x (c x) g :=
    Quotient.exact (s := s) (Classical.choose_spec (Quotient.exists_rep (Quotient.mk s x))).symm
  refine ⟨⟨c, fun x => Classical.choose (ex x), fun x => Classical.choose_spec (ex x), ?_⟩⟩
  intro x g hg
  exact congrArg choose (Quotient.sound (s := s) (a := x) (b := A.act x g)
    (show ∃ h, Arrow A H x (A.act x g) h from ⟨g, hg, rfl⟩)).symm

section Signed

variable (A : RightAction K X) (H : G → Prop)
  (neg : G → Bool) (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b))

def signed (R : Type w) [Field R] : Line A H R where
  weight _ g := if neg g then -1 else 1
  unit _ := by
    have e := mul K.one K.one
    rw [K.one_mul, Bool.xor_self] at e
    rw [e]; rfl
  mul _ g h _ _ := by rw [mul]; cases neg g <;> cases neg h <;> simp <;> grind

variable {A H neg}

theorem signed_blocked (R : Type w) [Field R] (x : X) :
    (signed A H neg mul R).blocked x ↔
      (-1 : R) ≠ 1 ∧ ∃ g, Arrow A H x x g ∧ neg g = true := by
  constructor
  · rintro ⟨g, p, ne⟩
    change (if neg g then (-1 : R) else 1) ≠ 1 at ne
    cases h : neg g with
    | false => simp [h] at ne
    | true => exact ⟨by simpa only [h, ↓reduceIte] using ne, g, p, h⟩
  · rintro ⟨ne, g, p, h⟩
    exact ⟨g, p, by simpa [signed, h] using ne⟩

/-- The existing signed coset test decides equality to the empty sum
in the actual rational coefficient quotient. -/
theorem coset_zero [LE X] {x c : X} {t : G} {kept : List G}
    (S : IsSubgroup K H) (ex : Coset.Exact A H x c t kept) :
    Coset.resultSign neg t kept = .zero ↔
      (whole (signed A H neg mul Rat).equations).Equal [⟨x, (1 : Rat)⟩] [] := by
  obtain ⟨T⟩ := has_section A S
  rw [Line.zero_iff _ T S, signed_blocked, ex.zero_iff mul]
  rw [and_iff_right (by decide : (-1 : Rat) ≠ 1), or_iff_left (by decide : (1 : Rat) ≠ 0)]
  rfl

/-- Without cancellation there is exactly one rational coefficient at the
certified target. The test for cancellation is the checker's own sign. -/
theorem coset_unique [LE X] {x c : X} {t : G} {kept : List G}
    (S : IsSubgroup K H) (ex : Coset.Exact A H x c t kept) (q : Rat) :
    (whole (signed A H neg mul Rat).equations).Equal [⟨x, (1 : Rat)⟩] [⟨c, q⟩] ↔
      Coset.resultSign neg t kept = .zero ∨ (if neg t then -1 else 1) = q := by
  obtain ⟨T⟩ := has_section A S
  have p : Arrow A H x c t := ⟨ex.minimum.permitted, ex.minimum.reaches⟩
  rw [Line.transport _ T S p, coset_zero mul S ex, Line.zero_iff _ T S,
    or_iff_left (by decide : (1 : Rat) ≠ 0)]
  simp [signed]

end Signed
end Canon.Coefficients
