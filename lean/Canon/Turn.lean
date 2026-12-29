import Canon.Elimination
import Canon.Pointed

/-! Exact rational phases in turns modulo one, with arbitrary integer roots. -/

namespace Canon.Torus

structure Turn where
  val : Rat
  reduced : val.floor = 0
  deriving DecidableEq, Repr

namespace Turn

def ofRat (r : Rat) : Turn :=
  ⟨r + ↑(-r.floor), by rw [Rat.floor_add_intCast]; omega⟩

theorem ext {p q : Turn} (h : p.val = q.val) : p = q := by
  cases p; cases q; congr

theorem of_val (p : Turn) : ofRat p.val = p := by
  apply ext
  simp [ofRat, p.reduced, Rat.add_zero]

theorem periodic (r : Rat) (k : Int) : ofRat (r + ↑k) = ofRat r := by
  apply ext
  simp only [ofRat, Rat.floor_add_intCast, Rat.intCast_neg, Rat.intCast_add]
  grind

theorem equal_iff (r s : Rat) : ofRat r = ofRat s ↔ ∃ k : Int, r = s + ↑k := by
  constructor
  · intro h
    have := congrArg val h
    refine ⟨r.floor - s.floor, ?_⟩
    simp only [ofRat, Rat.intCast_neg, Rat.intCast_sub] at *
    grind
  · rintro ⟨k,rfl⟩
    exact periodic _ _

instance : Zero Turn := ⟨ofRat 0⟩
instance : Add Turn := ⟨fun p q => ofRat (p.val + q.val)⟩
instance : Neg Turn := ⟨fun p => ofRat (-p.val)⟩
instance : Sub Turn := ⟨fun p q => p + -q⟩
instance : SMul Int Turn := ⟨fun k p => ofRat (↑k * p.val)⟩
instance : SMul Nat Turn := ⟨fun k p => (k : Int) • p⟩

theorem add (r s : Rat) : ofRat r + ofRat s = ofRat (r+s) := by
  change ofRat ((ofRat r).val + (ofRat s).val) = _
  apply (equal_iff ..).mpr
  refine ⟨-r.floor + -s.floor, ?_⟩
  simp only [ofRat, Rat.intCast_add]
  grind

theorem neg (r : Rat) : -ofRat r = ofRat (-r) := by
  change ofRat (-(ofRat r).val) = _
  apply (equal_iff ..).mpr
  refine ⟨r.floor, ?_⟩
  simp only [ofRat, Rat.intCast_neg]
  grind

theorem smul (k : Int) (r : Rat) : k • ofRat r = ofRat (↑k * r) := by
  change ofRat (↑k * (ofRat r).val) = _
  apply (equal_iff ..).mpr
  refine ⟨k * -r.floor, ?_⟩
  simp only [ofRat, Rat.intCast_mul]
  grind

theorem surj (p : Turn) : ∃ r, p = ofRat r := ⟨_,(of_val p).symm⟩

instance : Lean.Grind.IntModule Turn where
  add_zero p := by
    obtain ⟨r,rfl⟩ := surj p
    change ofRat r + ofRat 0 = _
    rw [add, Rat.add_zero]
  add_comm p q := by
    obtain ⟨r,rfl⟩ := surj p
    obtain ⟨s,rfl⟩ := surj q
    rw [add, add, Rat.add_comm]
  add_assoc p q t := by
    obtain ⟨r,rfl⟩ := surj p
    obtain ⟨s,rfl⟩ := surj q
    obtain ⟨u,rfl⟩ := surj t
    rw [add, add, add, add, Rat.add_assoc]
  neg_add_cancel p := by
    obtain ⟨r,rfl⟩ := surj p
    rw [neg, add]
    change _ = ofRat 0
    congr 1
    grind
  sub_eq_add_neg _ _ := rfl
  zero_zsmul p := by
    obtain ⟨r,rfl⟩ := surj p
    rw [smul]
    change _ = ofRat 0
    simp
  one_zsmul p := by
    obtain ⟨r,rfl⟩ := surj p
    simp [smul]
  add_zsmul m n p := by
    obtain ⟨r,rfl⟩ := surj p
    rw [smul, smul, smul, add, Rat.intCast_add, Rat.add_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl

def roots : Roots Turn where
  root q p := ofRat (p.val / ↑q)
  law q h p := by
    have nq : (q : Rat) ≠ 0 := by
      intro eq
      exact h (Rat.intCast_inj.mp (show (q : Rat) = ↑(0:Int) by simpa using eq))
    rw [smul, Rat.mul_comm, Rat.div_mul_cancel nq, of_val]

theorem half (p : Turn) : roots.root 2 p + roots.root 2 p = p := by
  have h := roots.law 2 (by decide) p
  rw [show (2 : Int) = 1 + 1 from rfl, Lean.Grind.IntModule.add_zsmul,
    Lean.Grind.IntModule.one_zsmul] at h
  exact h

theorem klein {f g : Pointed.Klein.V → Pointed.Klein.V → Turn}
    (hf : Pointed.Klein.Factor f) (hg : Pointed.Klein.Factor g) :
    Pointed.Klein.Gauge f g ↔ Pointed.Klein.invariant f = Pointed.Klein.invariant g :=
  Pointed.Klein.classify (roots.root 2) half hf hg

def minus : Turn := ofRat (1/2)

theorem order_two (p : Turn) : p + p = 0 ↔ p = 0 ∨ p = minus := by
  constructor
  · intro h
    have low := Rat.floor_le p.val
    have high := Rat.lt_floor_add_one p.val
    rw [p.reduced] at low high
    rw [← of_val p, add] at h
    obtain ⟨k, hk⟩ := (equal_iff _ 0).mp h
    have h₁ : 0 ≤ k := Rat.intCast_le_intCast.mp (by grind)
    have h₂ : k < 2 := Rat.intCast_lt_intCast.mp (by grind)
    rw [← of_val p]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · left
      exact congrArg ofRat (show p.val = 0 by grind)
    · right
      exact congrArg ofRat (show p.val = 1/2 by grind)
  · rintro (rfl | rfl) <;> decide +kernel

theorem minus_ne : minus ≠ 0 := by decide +kernel

/-- Two and only two rational-turn classes, with concrete representatives. -/
theorem klein_classes {f : Pointed.Klein.V → Pointed.Klein.V → Turn}
    (hf : Pointed.Klein.Factor f) :
    ∃ p, (p = 0 ∨ p = minus) ∧ Pointed.Klein.Gauge f (Pointed.Klein.representative p) := by
  have h := Pointed.Klein.order_two hf
  obtain ⟨valid,eq⟩ := Pointed.Klein.realised _ h
  exact ⟨_,(order_two _).mp h,(klein hf valid).mpr eq.symm⟩

theorem klein_distinct :
    ¬Pointed.Klein.Gauge (Pointed.Klein.representative (0 : Turn))
      (Pointed.Klein.representative minus) := by
  obtain ⟨v₁,h₁⟩ := Pointed.Klein.realised (0 : Turn) (by decide +kernel)
  obtain ⟨v₂,h₂⟩ := Pointed.Klein.realised minus (by decide +kernel)
  rw [klein v₁ v₂, h₁, h₂]
  exact Ne.symm minus_ne

end Turn
end Canon.Torus
