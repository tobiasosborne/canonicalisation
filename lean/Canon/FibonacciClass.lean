import Canon.Fibonacci

/-!
Complete gauge classification of the Fibonacci fusion rules. Every vertex
factor is free and every coordinate of the pentagon is used as stated. The
only hypothesis beyond the pentagon is that the ten unit symbols are units.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
variable {K : Type} [CommRing K]

/-- The fifteen admissible coordinates, unit legs first. -/
theorem move_cases {a b c d e f : Charge} (m : Move a b c d e f) :
    (a = one ∧ b = one ∧ c = one ∧ d = one ∧ e = one ∧ f = one) ∨
    (a = one ∧ b = one ∧ c = tau ∧ d = tau ∧ e = one ∧ f = tau) ∨
    (a = one ∧ b = tau ∧ c = one ∧ d = tau ∧ e = tau ∧ f = tau) ∨
    (a = one ∧ b = tau ∧ c = tau ∧ d = one ∧ e = tau ∧ f = one) ∨
    (a = one ∧ b = tau ∧ c = tau ∧ d = tau ∧ e = tau ∧ f = tau) ∨
    (a = tau ∧ b = one ∧ c = one ∧ d = tau ∧ e = tau ∧ f = one) ∨
    (a = tau ∧ b = one ∧ c = tau ∧ d = one ∧ e = tau ∧ f = tau) ∨
    (a = tau ∧ b = one ∧ c = tau ∧ d = tau ∧ e = tau ∧ f = tau) ∨
    (a = tau ∧ b = tau ∧ c = one ∧ d = one ∧ e = one ∧ f = tau) ∨
    (a = tau ∧ b = tau ∧ c = one ∧ d = tau ∧ e = tau ∧ f = tau) ∨
    (a = tau ∧ b = tau ∧ c = tau ∧ d = one ∧ e = tau ∧ f = tau) ∨
    (a = tau ∧ b = tau ∧ c = tau ∧ d = tau ∧ (e = one ∨ e = tau) ∧ (f = one ∨ f = tau)) := by
  revert m
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [Move, fuse]

/-- The ten one-by-one blocks with a unit leg are invertible. -/
def UnitsInvertible (F : Table K) : Prop :=
  ∀ a b c d e f, Move a b c d e f → a = one ∨ b = one ∨ c = one → ∃ y, F a b c d e f * y = 1

/-- Every consistent table has a normal form over the same ring. The gauge is
explicit, and no root is extracted. -/
theorem classification (F : Table K) (units : UnitsInvertible F) (h : Pentagon F) :
    Equivalent F (table (invariant F)) ∧ invariant F * invariant F + invariant F = 1 := by
  have unit (a b c d e f : Charge) (m : Move a b c d e f) (i : a = one ∨ b = one ∨ c = one) :=
    units a b c d e f m i
  obtain ⟨x',hx⟩ := unit one one tau tau one tau (by decide) (by decide)
  obtain ⟨y',hy⟩ := unit tau one one tau tau one (by decide) (by decide)
  obtain ⟨n0,h0⟩ := unit one one one one one one (by decide) (by decide)
  obtain ⟨n1,h1⟩ := unit one tau one tau tau tau (by decide) (by decide)
  obtain ⟨n2,h2⟩ := unit one tau tau one tau one (by decide) (by decide)
  obtain ⟨n3,h3⟩ := unit one tau tau tau tau tau (by decide) (by decide)
  obtain ⟨n4,h4⟩ := unit tau one tau one tau tau (by decide) (by decide)
  obtain ⟨n5,h5⟩ := unit tau one tau tau tau tau (by decide) (by decide)
  obtain ⟨n6,h6⟩ := unit tau tau one one one tau (by decide) (by decide)
  obtain ⟨n7,h7⟩ := unit tau tau one tau tau tau (by decide) (by decide)
  have c0 := h ⟨one,one,one,one,one,one,one,one,one⟩ (by simp [Cell.Admissible, fuse])
  have c1 := h ⟨one,one,tau,one,one,tau,tau,tau,tau⟩ (by simp [Cell.Admissible, fuse])
  have c2 := h ⟨one,one,tau,tau,one,tau,one,one,one⟩ (by simp [Cell.Admissible, fuse])
  have c3 := h ⟨one,one,tau,tau,one,tau,tau,tau,tau⟩ (by simp [Cell.Admissible, fuse])
  have c4 := h ⟨tau,one,one,tau,tau,tau,tau,tau,one⟩ (by simp [Cell.Admissible, fuse])
  have c5 := h ⟨tau,one,one,tau,tau,tau,tau,tau,tau⟩ (by simp [Cell.Admissible, fuse])
  have c6 := h ⟨tau,tau,one,one,one,one,one,tau,one⟩ (by simp [Cell.Admissible, fuse])
  have c7 := h ⟨tau,tau,one,one,tau,tau,one,tau,tau⟩ (by simp [Cell.Admissible, fuse])
  simp [short, long, fuse] at c0 c1 c2 c3 c4 c5 c6 c7
  have u0 : F one one one one one one = 1 := by grind
  have u1 : F one tau one tau tau tau = 1 := by grind
  have u2 : F one one tau tau one tau * F one tau tau one tau one = 1 := by grind
  have u3 : F one tau tau tau tau tau = 1 := by grind
  have u4 : F tau one tau one tau tau = F one one tau tau one tau * F tau one one tau tau one := by
    grind
  have u5 : F tau one tau tau tau tau = F one one tau tau one tau * F tau one one tau tau one := by
    grind
  have u6 : F tau one one tau tau one * F tau tau one one one tau = 1 := by grind
  have u7 : F tau tau one tau tau tau = 1 := by grind
  clear c0 c1 c2 c3 c4 c5 c6 c7 h0 h1 h2 h3 h4 h5 h6 h7 unit units
  let G : Gauge K := {
    v := fun a b _ => match a, b with
      | one, tau => F one one tau tau one tau
      | tau, one => y'
      | _, _ => 1
    w := fun a b _ => match a, b with
      | one, tau => x'
      | tau, one => F tau one one tau tau one
      | _, _ => 1
    inv := by intro a b c; cases a <;> cases b <;> grind }
  let m : Parameters K := {
    f := F tau tau tau one tau tau
    p := invariant F
    q := F tau tau tau tau one tau * F one one tau tau one tau
    u := F tau tau tau tau tau one * F tau one one tau tau one
    v := F tau tau tau tau tau tau }
  have first : Same (transform G F) (strict m) := by
    intro a b c d e f valid
    rcases move_cases valid with h | h | h | h | h | h | h | h | h | h | h | h
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
      obtain ⟨rfl,rfl,rfl,rfl,rfl | rfl,rfl | rfl⟩ := h <;>
        simp only [transform, G, m, strict, invariant] <;> grind
    all_goals
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
      simp only [transform, G, m, strict]
      grind
  obtain ⟨f1,v1,qu,root⟩ := forced m (first.pentagon (gauge_pentagon G F h))
  refine ⟨Equivalent.trans ⟨G,first⟩ ?_, root⟩
  -- The upper right entry is a unit because its product with `u (p + 1)` is one.
  let G' : Gauge K := {
    v := fun a b c => match a, b, c with
      | tau, tau, one => m.u * (m.p + 1)
      | _, _, _ => 1
    w := fun a b c => match a, b, c with
      | tau, tau, one => m.q
      | _, _, _ => 1
    inv := by intro a b c; cases a <;> cases b <;> cases c <;> grind }
  have mp : m.p = invariant F := rfl
  refine ⟨G', ?_⟩
  rw [← mp]
  intro a b c d e f valid
  rcases move_cases valid with h | h | h | h | h | h | h | h | h | h | h | h
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl | rfl,rfl | rfl⟩ := h <;>
      simp only [transform, G', strict, table] <;> grind
  all_goals
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    simp only [transform, G', strict, table]
    grind

/-- Two consistent tables are gauge equivalent exactly when their invariants agree. -/
theorem equivalent_iff {F G : Table K} (uF : UnitsInvertible F) (hF : Pentagon F)
    (uG : UnitsInvertible G) (hG : Pentagon G) :
    Equivalent F G ↔ invariant F = invariant G := by
  constructor
  · exact Equivalent.invariant
  · intro h
    have hf := (classification F uF hF).1
    rw [h] at hf
    exact hf.trans (classification G uG hG).1.symm

theorem units_table (a : K) : UnitsInvertible (table a) := by
  intro p q r s e f _ unit
  have : table a p q r s e f = 1 := by
    cases p <;> cases q <;> cases r <;> simp_all [table]
  refine ⟨1, ?_⟩
  rw [this]
  grind

/-- Gauge classes over K correspond to the roots of a² + a = 1 in K. -/
theorem classes (F : Table K) :
    UnitsInvertible F ∧ Pentagon F ↔ ∃ a : K, a * a + a = 1 ∧ Equivalent F (table a) := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨_, (classification F u h).2, (classification F u h).1⟩
  · rintro ⟨a,ha,h⟩
    refine ⟨?_, h.symm.pentagon (sufficient a ha)⟩
    obtain ⟨g,h⟩ := h
    intro p q r s e f m unit
    obtain ⟨y,hy⟩ := units_table a p q r s e f m unit
    rw [← h _ _ _ _ _ _ m] at hy
    refine ⟨g.v p q e * g.v e r s * (g.w q r f * g.w p f s) * y, ?_⟩
    rw [← hy]
    simp only [transform]
    grind

end Canon.Fibonacci
