import Canon.Skeleton

/-!
# Comparing projective composition on the skeleton

For a fixed action and the same ambient associator, the difference of two
composition tables is a 2-cocycle on the action groupoid. Its restrictions
to the representative stabilisers suffice to test for a change of basis.
The formula below lifts local rephasings to a witness on *every* arrow.
-/

namespace Canon.Skeleton

open Composition Chain
open Lean.Grind

universe u v w

variable {G : Type u} {X : Type v} {P : Type w} {K : Group G}
  {A : RightAction K X} {H : G → Prop}

/-- One permitted transport to a common object in each component. -/
structure Section (A : RightAction K X) (H : G → Prop) where
  rep : X → X
  path : X → G
  walk : ∀ x, Arrow A H x (rep x) (path x)
  same : ∀ x g, H g → rep (A.act x g) = rep x

namespace Section

/-- A family of canonicalisation results supplies the section directly. -/
def ofMinima (S : IsSubgroup K H) {le : X → X → Prop} [Std.Antisymm le]
    (rep : X → X) (path : X → G) (minima : ∀ x, Minimum A le x (rep x) (path x) H) :
    Section A H where
  rep := rep
  path := path
  walk x := ⟨(minima x).permitted, (minima x).reaches⟩
  same x g hg := ((same_iff S (minima x) (minima (A.act x g))).mpr ⟨g, hg, rfl⟩).symm

variable (T : Section A H)

def loop (x : X) (g : G) : G := normalise K (T.path x) g (T.path (A.act x g))

theorem loop_fixes (S : IsSubgroup K H) (x : X) {g : G} (hg : H g) :
    stabiliser A H (T.rep x) (T.loop x g) := by
  have a := (normalise_iff S (T.walk x) (T.walk (A.act x g)) g).mpr ⟨hg, rfl⟩
  exact ⟨a.1, a.2.trans (T.same x g hg)⟩

theorem square (x : X) (g : G) :
    K.mul (T.path x) (T.loop x g) = K.mul g (T.path (A.act x g)) := by
  rw [loop, normalise, ← K.mul_assoc, ← K.mul_assoc, K.mul_inv, K.one_mul]

theorem loop_mul (x : X) (g h : G) :
    K.mul (T.loop x g) (T.loop (A.act x g) h) = T.loop x (K.mul g h) := by
  rw [loop, loop, normalise_mul, loop, A.act_mul]

theorem loop_one (x : X) : T.loop x K.one = K.one := by
  rw [loop, A.act_one, normalise_id]

theorem rep_idem (x : X) : T.rep (T.rep x) = T.rep x := by
  have e := T.same x (T.path x) (T.walk x).1
  rwa [(T.walk x).2] at e

end Section

variable [IntModule P]

/-- Difference convention: target phases minus source phases. -/
def Closed (A : RightAction K X) (H : G → Prop) (a : X → G → G → P) : Prop :=
  ∀ x g h k, H g → H h → H k →
    a x g h + a x (K.mul g h) k = a (A.act x g) h k + a x g (K.mul h k)

def Normalised (K : Group G) (a : X → G → G → P) : Prop :=
  ∀ x g, a x K.one g = 0 ∧ a x g K.one = 0

def Twisted (A : RightAction K X) (H : G → Prop) (ω : G → G → G → P)
    (a : X → G → G → P) : Prop :=
  ∀ x g h k, H g → H h → H k →
    a x g h + a x (K.mul g h) k = a (A.act x g) h k + a x g (K.mul h k) + ω g h k

theorem closed_difference {a b : X → G → G → P} {ω : G → G → G → P}
    (p : Twisted A H ω a) (q : Twisted A H ω b) :
    Closed A H (fun x g h => b x g h - a x g h) := by
  intro x g h k hg hh hk
  have e := p x g h k hg hh hk
  have f := q x g h k hg hh hk
  grind

/-- Gauge evaluated on an arrow, from the two ways around the section square. -/
def correction (T : Section A H) (a : X → G → G → P) (x : X) (g : G) : P :=
  a x g (T.path (A.act x g)) - a x (T.path x) (T.loop x g)

variable {a : X → G → G → P} (T : Section A H)

theorem descent_identity (S : IsSubgroup K H) (c : Closed A H a)
    (x : X) (g h : G) (hg : H g) (hh : H h) :
    a x g h = a (T.rep x) (T.loop x g) (T.loop (A.act x g) h) +
      (correction T a x g + correction T a (A.act x g) h - correction T a x (K.mul g h)) := by
  have e₁ := c x g h _ hg hh (T.walk (A.act (A.act x g) h)).1
  have e₂ := c x g (T.path (A.act x g)) (T.loop (A.act x g) h) hg
    (T.walk (A.act x g)).1 (T.loop_fixes S _ hh).1
  have e₃ := c x (T.path x) (T.loop x g) (T.loop (A.act x g) h)
    (T.walk x).1 (T.loop_fixes S _ hg).1 (T.loop_fixes S _ hh).1
  rw [T.square (A.act x g)] at e₂
  rw [T.square, (T.walk x).2, T.loop_mul] at e₃
  unfold correction
  rw [← A.act_mul]
  grind

/-- A normalised change of basis solving δb = a on all arrows. -/
def Solves (A : RightAction K X) (H : G → Prop) (a : X → G → G → P)
    (b : X → G → P) : Prop :=
  (∀ x, b x K.one = 0) ∧ ∀ x g h, H g → H h →
    a x g h = b x g + b (A.act x g) h - b x (K.mul g h)

/-- Only read the values of b on loops at representatives. -/
def OnLoops (T : Section A H) (a : X → G → G → P) (b : X → G → P) : Prop :=
  ∀ r, T.rep r = r → b r K.one = 0 ∧
    ∀ g h, stabiliser A H r g → stabiliser A H r h →
      a r g h = b r g + b r h - b r (K.mul g h)

def liftGauge (T : Section A H) (a : X → G → G → P) (b : X → G → P)
    (x : X) (g : G) : P :=
  correction T a x g + b (T.rep x) (T.loop x g)

theorem lift_exact (S : IsSubgroup K H) (c : Closed A H a) (n : Normalised K a)
    {b : X → G → P} (hb : OnLoops T a b) : Solves A H a (liftGauge T a b) := by
  constructor
  · intro x
    rw [liftGauge, correction, A.act_one, T.loop_one, (n _ _).1, (n _ _).2,
      (hb _ (T.rep_idem x)).1]
    grind
  · intro x g h hg hh
    have e := (hb _ (T.rep_idem x)).2 _ _ (T.loop_fixes S x hg)
      (T.same x g hg ▸ T.loop_fixes S (A.act x g) hh :
        stabiliser A H (T.rep x) (T.loop (A.act x g) h))
    rw [T.loop_mul] at e
    unfold liftGauge
    rw [T.same x g hg, descent_identity T S c x g h hg hh, e]
    grind

theorem restrict_exact {b : X → G → P} (hb : Solves A H a b) : OnLoops T a b := by
  intro r _
  refine ⟨hb.1 r, ?_⟩
  intro g h hg hh
  rw [hb.2 r g h hg.1 hh.1, show A.act r g = r from hg.2]

/-- At fixed ambient twist, there is no further obstruction between orbits.
This statement applies to arbitrary abelian phase groups, including R/Z. -/
theorem stabilisers_iff (S : IsSubgroup K H) (c : Closed A H a) (n : Normalised K a) :
    (∃ b, Solves A H a b) ↔ ∃ b, OnLoops T a b :=
  ⟨fun ⟨b, hb⟩ => ⟨b, restrict_exact T hb⟩,
   fun ⟨b, hb⟩ => ⟨liftGauge T a b, lift_exact T S c n hb⟩⟩

/-- The two tables can have the same *nonzero* twist. Only their difference
is compared to a coboundary. -/
theorem compare_iff (S : IsSubgroup K H) {b : X → G → G → P} {ω : G → G → G → P}
    (ha : Twisted A H ω a) (hb : Twisted A H ω b)
    (na : Normalised K a) (nb : Normalised K b) :
    (∃ f, Solves A H (fun x g h => b x g h - a x g h) f) ↔
      ∃ f, OnLoops T (fun x g h => b x g h - a x g h) f := by
  apply stabilisers_iff T S (closed_difference ha hb)
  intro x g
  dsimp only
  rw [(na x g).1, (nb x g).1, (na x g).2, (nb x g).2]
  grind

end Canon.Skeleton
