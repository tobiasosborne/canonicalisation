import Std

/-!
# Canonicalisation by successive stabilisers

All witnesses are group elements. Multiplication is in application order.
The results are conditional on the supplied actions and minima, independently
of how the witnesses were found.
-/

namespace Canon.Composition

universe u v w

structure Group (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

variable {G : Type u} {X : Type v} {Y : Type w} {K : Group G}

structure RightAction (K : Group G) (X : Type v) where
  act : X → G → X
  act_one : ∀ x, act x K.one = x
  act_mul : ∀ x g h, act (act x g) h = act x (K.mul g h)

def RightAction.Fixes (A : RightAction K X) (c : X) (s : G) : Prop :=
  A.act c s = c

def RightAction.diagonal (A : RightAction K X) (B : RightAction K Y) :
    RightAction K (X × Y) where
  act p g := (A.act p.1 g, B.act p.2 g)
  act_one p := Prod.ext (A.act_one p.1) (B.act_one p.2)
  act_mul p g h := Prod.ext (A.act_mul p.1 g h) (B.act_mul p.2 g h)

variable {A : RightAction K X} {B : RightAction K Y}
  {x c : X} {y d : Y} {t s : G}

/-- Every transport to the same target factors through the chosen one. -/
theorem transport_iff (ht : A.act x t = c) (g : G) :
    A.act x g = c ↔ ∃ r, A.Fixes c r ∧ g = K.mul t r := by
  constructor
  · intro hg
    have cancel : K.mul t (K.mul (K.inv t) g) = g := by
      rw [← K.mul_assoc, K.mul_inv, K.one_mul]
    refine ⟨K.mul (K.inv t) g, ?_, cancel.symm⟩
    unfold RightAction.Fixes
    rw [← ht, A.act_mul, cancel]
    exact hg.trans ht.symm
  · rintro ⟨r, hr, rfl⟩
    rw [← A.act_mul, ht]
    exact hr

/-- Two images agree exactly when following one transport and undoing the
other takes the first input to the second. -/
theorem relative_transport {z : X} :
    A.act x t = A.act z s ↔ A.act x (K.mul t (K.inv s)) = z := by
  constructor
  · intro h
    rw [← A.act_mul, h, A.act_mul, K.mul_inv, A.act_one]
  · intro h
    rw [← h, A.act_mul, K.mul_assoc, K.inv_mul, K.mul_one]

/-- For a Boolean sign character, `true` denotes a negative element. -/
theorem sign_independent_iff (ht : A.act x t = c) (neg : G → Bool)
    (hmul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h)) :
    (∀ g, A.act x g = c → neg g = neg t) ↔
      ∀ r, A.Fixes c r → neg r = false := by
  constructor
  · intro h r hr
    have e := h (K.mul t r) ((transport_iff ht _).mpr ⟨r, hr, rfl⟩)
    rw [hmul] at e
    exact Bool.xor_right_inj.mp (e.trans (Bool.xor_false _).symm)
  · intro h g hg
    obtain ⟨r, hr, rfl⟩ := (transport_iff ht g).mp hg
    rw [hmul, h r hr, Bool.xor_false]

theorem fixes_diagonal_iff :
    (A.diagonal B).Fixes (c, d) s ↔ A.Fixes c s ∧ B.Fixes d s :=
  ⟨Prod.mk.inj, fun h => Prod.ext h.1 h.2⟩

/-- The remaining freedom after transporting a pair is precisely the
intersection of the two target stabilisers. -/
theorem pair_transport_iff (ht : (A.diagonal B).act (x, y) t = (c, d)) (g : G) :
    (A.diagonal B).act (x, y) g = (c, d) ↔
      ∃ r, (A.Fixes c r ∧ B.Fixes d r) ∧ g = K.mul t r :=
  (transport_iff ht g).trans (exists_congr fun _ => and_congr_left' fixes_diagonal_iff)

/-- A permitted witness attaining a least image. By default all elements
are permitted. A second stage can instead supply `A.Fixes c`. -/
structure Minimum (A : RightAction K X) (le : X → X → Prop)
    (x c : X) (t : G) (allowed : G → Prop := fun _ => True) : Prop where
  permitted : allowed t
  reaches : A.act x t = c
  least : ∀ g, allowed g → le c (A.act x g)

variable {leX : X → X → Prop} {leY : Y → Y → Prop}

/-- Non-strict lexicographic comparison. Only equal first coordinates
require comparison of the second coordinates. -/
def LexLE (leX : X → X → Prop) (leY : Y → Y → Prop) (p q : X × Y) : Prop :=
  leX p.1 q.1 ∧ (p.1 = q.1 → leY p.2 q.2)

/-- Transport both coordinates by `t`, then minimise the second under the
stabiliser of the first. The product witnesses a global least image. -/
theorem compose (ht : Minimum A leX x c t)
    (hs : Minimum B leY (B.act y t) d s (A.Fixes c)) :
    Minimum (A.diagonal B) (LexLE leX leY) (x, y) (c, d) (K.mul t s) := by
  refine ⟨trivial, Prod.ext ?_ ?_, ?_⟩
  · exact (transport_iff ht.reaches _).mpr ⟨s, hs.permitted, rfl⟩
  · exact (B.act_mul y t s).symm.trans hs.reaches
  · intro g _
    refine ⟨ht.least g trivial, ?_⟩
    intro tie
    obtain ⟨r, hr, rfl⟩ := (transport_iff ht.reaches g).mp tie.symm
    change leY d (B.act y (K.mul t r))
    rw [← B.act_mul]
    exact hs.least r hr

theorem Minimum.unique [Std.Antisymm leX] {allowed : G → Prop} {c' : X} {t' : G}
    (h : Minimum A leX x c t allowed) (h' : Minimum A leX x c' t' allowed) :
    c = c' := by
  have fwd := h.least t' h'.permitted
  have rev := h'.least t h.permitted
  rw [h'.reaches] at fwd
  rw [h.reaches] at rev
  exact Std.Antisymm.antisymm (r := leX) _ _ fwd rev

instance [Std.Antisymm leX] [Std.Antisymm leY] : Std.Antisymm (LexLE leX leY) where
  antisymm p q h k := by
    have eq := Std.Antisymm.antisymm (r := leX) p.1 q.1 h.1 k.1
    exact Prod.ext eq (Std.Antisymm.antisymm (r := leY) _ _ (h.2 eq) (k.2 eq.symm))

/-- Both witnesses may change, including the transport of the second input. -/
theorem tie_independent [Std.Antisymm leX] [Std.Antisymm leY]
    {c' : X} {d' : Y} {t' s' : G}
    (ht : Minimum A leX x c t) (hs : Minimum B leY (B.act y t) d s (A.Fixes c))
    (ht' : Minimum A leX x c' t') (hs' : Minimum B leY (B.act y t') d' s' (A.Fixes c')) :
    (c, d) = (c', d') :=
  (compose ht hs).unique (compose ht' hs')

end Canon.Composition
