import Canon.OpenGlue
import Canon.Wreath

/-!
# Symmetries seen from the legs

Copies of an open component can be exchanged, but a symmetry that fixes every
leg leaves each copy in its place. The second part joins two objects along a
marked cut and keeps only the legs that stay open. The group on these legs, the
subgroup that fixes them and its odd elements follow from the two groups on the
legs and the orders of their kernels.
-/

namespace Canon

open Composition Chain Open

/-! ## Copies of one component -/

namespace Legs

open CycleSymmetry Wreath

variable {G T : Type} {K : Group G} {n : Nat} {H : G → Prop}

/-- Leg `t` of copy `i` goes to the copy that takes its place. -/
def action (A : RightAction K T) (n : Nat) : RightAction (group K n) (Fin n × T) where
  act e g := (g.perm e.1, A.act e.2 (g.parts e.1))
  act_one _ := Prod.ext rfl (A.act_one _)
  act_mul _ _ _ := Prod.ext rfl (A.act_mul _ _ _)

/-- If a component has a leg, a symmetry of `n` copies fixes all legs exactly
if it moves no copy and fixes the legs of every single one. -/
theorem fixes_iff [Nonempty T] (A : RightAction K T) (g : Move G n) :
    (∀ e, (action A n).act e g = e) ↔
      (∀ i, g.perm i = i) ∧ ∀ i t, A.act t (g.parts i) = t := by
  constructor
  · intro fix
    exact ⟨fun i => congrArg Prod.fst (fix (i, Classical.ofNonempty)),
      fun i t => congrArg Prod.snd (fix (i, t))⟩
  · rintro ⟨perm, parts⟩ ⟨i, t⟩
    exact Prod.ext (perm i) (parts i t)

/-- Without legs nothing is seen, so every exchange is in the kernel. -/
theorem fixes_closed (closed : T → False) (A : RightAction K T) (g : Move G n) :
    ∀ e, (action A n).act e g = e := fun e => (closed e.2).elim

end Legs

/-! ## Joining two objects -/

namespace Join

universe u v w z

variable {G G' : Type u} {B B' : Type v} {F : Type w} {E : Type z}
  {K : Group G} {K' : Group G'} {L : Group B} {L' : Group B'}
  {H : G → Prop} {H' : G' → Prop}

/-- Elements that fix every leg in a set. -/
def Fixing (T : RightAction K E) (still : E → Prop) (g : G) : Prop :=
  ∀ e, still e → T.act e g = e

theorem fixing_subgroup (T : RightAction K E) (still : E → Prop) :
    IsSubgroup K (Fixing T still) := by
  refine ⟨fun e _ => T.act_one e, fun hg hh e he => ?_, fun hg e he => ?_⟩
  · rw [← T.act_mul, hg e he, hh e he]
  · conv => lhs; rw [← hg e he, T.act_mul, K.mul_inv, T.act_one]

variable (ρ : Hom K L) (ρ' : Hom K' L') (A : RightAction (pair L L') F)
  (T : RightAction (pair L L') E) (free : E → Prop)

/-- Effects on the legs that preserve the cut and fix the open legs. -/
def Cut (H : G → Prop) (H' : G' → Prop) (f : F) (b : B × B') : Prop :=
  stabiliser A (Both (ρ.Image H) (ρ'.Image H')) f b ∧ Fixing T free b

/-- Marked symmetries that fix the open legs. -/
def Still (H : G → Prop) (H' : G' → Prop) (f : F) (a : G × G') : Prop :=
  Marked ρ ρ' A H H' f a ∧ Fixing T free ((ρ.both ρ').map a)

variable {ρ ρ' A T free} {f : F}

/-- The effects on the open legs are those of the stabiliser of the cut. The
search needs no other information about the two sides. -/
theorem image (effect : E → E) :
    (∃ a, Marked ρ ρ' A H H' f a ∧
        ∀ e, free e → T.act e ((ρ.both ρ').map a) = effect e) ↔
      ∃ b, stabiliser A (Both (ρ.Image H) (ρ'.Image H')) f b ∧
        ∀ e, free e → T.act e b = effect e := by
  rw [← marked_image]
  constructor
  · rintro ⟨a, ha, eq⟩
    exact ⟨_, ⟨a, ha, rfl⟩, eq⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, eq⟩
    exact ⟨a, ha, eq⟩

theorem still_subgroup (S : IsSubgroup K H) (S' : IsSubgroup K' H') :
    IsSubgroup (pair K K') (Still ρ ρ' A T free H H' f) := by
  have M := marked_subgroup (ρ := ρ) (ρ' := ρ') (A := A) (f := f) S S'
  have N := fixing_subgroup T free
  refine ⟨⟨M.one, ?_⟩, ?_, ?_⟩
  · rw [Hom.map_one]
    exact N.one
  · rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨M.mul ha hb, ?_⟩
    rw [Hom.map_mul]
    exact N.mul ea eb
  · rintro a ⟨ha, ea⟩
    refine ⟨M.inv ha, ?_⟩
    rw [Hom.map_inv]
    exact N.inv ea

theorem still_image :
    (ρ.both ρ').Image (Still ρ ρ' A T free H H' f) = Cut ρ ρ' A T free H H' f := by
  funext b
  apply propext
  constructor
  · rintro ⟨a, ⟨ha, still⟩, rfl⟩
    exact ⟨marked_image ▸ ⟨a, ha, rfl⟩, still⟩
  · rintro ⟨hb, still⟩
    rw [← marked_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, ⟨ha, still⟩, rfl⟩

theorem still_kernel :
    (ρ.both ρ').Kernel (Still ρ ρ' A T free H H' f) =
      Both (ρ.Kernel H) (ρ'.Kernel H') := by
  rw [← marked_kernel (A := A) (f := f)]
  funext a
  apply propext
  constructor
  · rintro ⟨⟨ha, _⟩, eq⟩
    exact ⟨ha, eq⟩
  · rintro ⟨ha, eq⟩
    refine ⟨⟨ha, ?_⟩, eq⟩
    rw [eq]
    exact (fixing_subgroup T free).one

/-- The number of symmetries of a join that fix every open leg. -/
theorem kernel_order (S : IsSubgroup K H) (S' : IsSubgroup K' H') {m k k' : Nat}
    (cut : HasOrder (Cut ρ ρ' A T free H H' f) m)
    (left : HasOrder (ρ.Kernel H) k) (right : HasOrder (ρ'.Kernel H') k') :
    HasOrder (Still ρ ρ' A T free H H' f) (m * (k * k')) :=
  (ρ.both ρ').extension_order (still_subgroup S S') (still_image ▸ cut)
    (still_kernel ▸ both_order left right)

/-! ## Signs -/

variable {neg : G → Bool} {neg' : G' → Bool}

/-- An odd symmetry that fixes the legs of one side makes the join vanish. -/
theorem odd_left (S' : IsSubgroup K' H') (one : neg' K'.one = false) {k : G}
    (hk : ρ.Kernel H k) (odd : neg k = true) :
    ∃ a, Still ρ ρ' A T free H H' f a ∧ (neg a.1 ^^ neg' a.2) = true := by
  have both : Both (ρ.Kernel H) (ρ'.Kernel H') (k, K'.one) := ⟨hk, S'.one, ρ'.map_one⟩
  rw [← still_kernel (A := A) (T := T) (free := free) (f := f)] at both
  exact ⟨_, both.1, by simp only [odd, one, Bool.xor_false]⟩

theorem odd_right (S : IsSubgroup K H) (one : neg K.one = false) {k : G'}
    (hk : ρ'.Kernel H' k) (odd : neg' k = true) :
    ∃ a, Still ρ ρ' A T free H H' f a ∧ (neg a.1 ^^ neg' a.2) = true := by
  have both : Both (ρ.Kernel H) (ρ'.Kernel H') (K.one, k) := ⟨⟨S.one, ρ.map_one⟩, hk⟩
  rw [← still_kernel (A := A) (T := T) (free := free) (f := f)] at both
  exact ⟨_, both.1, by simp only [odd, one, Bool.false_xor]⟩

/-- If neither side vanishes, both signs are functions of the legs. The join then
vanishes exactly if an odd effect preserves the cut and fixes the open legs. -/
theorem odd_kernel_iff {χ : B → Bool} {χ' : B' → Bool}
    (left : ∀ g, H g → neg g = χ (ρ.map g)) (right : ∀ g, H' g → neg' g = χ' (ρ'.map g)) :
    (∃ a, Still ρ ρ' A T free H H' f a ∧ (neg a.1 ^^ neg' a.2) = true) ↔
      ∃ b, Cut ρ ρ' A T free H H' f b ∧ (χ b.1 ^^ χ' b.2) = true := by
  rw [← still_image]
  constructor
  · rintro ⟨a, ha, odd⟩
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    rw [left _ ha.1.1.1, right _ ha.1.1.2] at odd
    exact odd
  · rintro ⟨_, ⟨a, ha, rfl⟩, odd⟩
    refine ⟨a, ha, ?_⟩
    rw [left _ ha.1.1.1, right _ ha.1.1.2]
    exact odd

end Join

end Canon
