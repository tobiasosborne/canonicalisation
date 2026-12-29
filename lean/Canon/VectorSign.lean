import Canon.VectorContraction

/-!
# Signed transport between arbitrary contracted vector products

A whole-pair permutation is even. Each flip contributes the grade
and the metric bit together, so either every transport has the same
sign or a single available flip toggles it.
-/

namespace Canon.VectorContraction
open CycleSymmetry ArrayParity
open Wiring (Boundary relabel negative)

variable {n : Nat} {metric : Option Bool}

def bit (odd : Bool) (g : Moves n metric) : Bool :=
  (odd && Wreath.parity g.1) ^^ (metric.getD false && negative g.2.val.toBij)

def cancels (n : Nat) (m : Option Bool) (odd : Bool) : Bool :=
  decide (0 < n) && m.isSome && (odd ^^ m.getD false)

def result (n : Nat) (m : Option Bool) (odd parity : Bool) : Sign :=
  if cancels n m odd then .zero else if odd && parity then .negative else .positive

theorem parity_inv (w : Sym n) : Wreath.parity w.symm = Wreath.parity w := by
  have one : w.trans w.symm = Bij.refl _ := Bij.ext w.left
  have h := parity_mul w w.symm
  rw [one,Wreath.parity_one] at h
  exact Eq.symm (by simpa using h)

theorem lift_bit (w v : Sym (2*n)) (odd : Bool) (u : Labels n metric) :
    bit odd (lift w v u,u) =
      ((odd && (Wreath.parity w ^^ Wreath.parity v)) ^^
       ((odd ^^ metric.getD false) && negative u.val.toBij)) := by
  simp only [bit, lift, parity_mul, parity_inv, parity_ends]
  cases odd <;> cases metric.getD false <;> cases negative u.val.toBij <;>
    simp

private theorem label_bits (m : Option Bool) (odd : Bool) (n : Nat) (b : Bool) :
    (∃ u : Labels n m, ((odd ^^ m.getD false) && negative u.val.toBij) = b) ↔
      b = false ∨ cancels n m odd = true := by
  constructor
  · rintro ⟨u,rfl⟩
    by_cases h : negative u.val.toBij = false
    · exact .inl (by simp [h])
    have pos : 0 < n := by
      apply Classical.byContradiction
      intro e
      have z : n = 0 := by omega
      subst n
      exact h (by simp [negative, xorFin, xorList])
    have some : m.isSome = true := by
      rcases u.property with ok | no
      · exact ok
      · exact absurd (show negative u.val.toBij = false from by
          change xorFin (Wiring.flips u.val) = false
          rw [no, xorFin_const]
          rfl) h
    cases delta : (odd ^^ m.getD false)
    · exact .inl rfl
    · exact .inr (by simp [cancels,pos,some,delta])
  · rintro (rfl | c)
    · refine ⟨identity n m,?_⟩
      have e : negative (identity n m).val.toBij = false :=
        Wiring.whole_pairs_positive (Bij.refl _)
      rw [e,Bool.and_false]
    · obtain ⟨⟨pos,some⟩,delta⟩ := Bool.and_eq_true_iff.mp c |>.imp_left Bool.and_eq_true_iff.mp
      let i : Fin n := ⟨0,of_decide_eq_true pos⟩
      cases b
      · exact ⟨identity n m, by
          have e : negative (identity n m).val.toBij = false :=
            Wiring.whole_pairs_positive (Bij.refl _)
          rw [e,Bool.and_false]⟩
      · exact ⟨⟨relabel (fun j => if j = i then true else false) (Bij.refl _),.inl some⟩,
          by simp only [delta, Bool.true_and]; exact Wiring.single_flip_negative i⟩

theorem signs (w v : Sym (2*n)) (m : Option Bool) (odd b : Bool) :
    (∃ g : Moves n m, act w g = v ∧ bit odd g = b) ↔
      (result n m odd (Wreath.parity w ^^ Wreath.parity v)).allows b = true := by
  let d := odd && (Wreath.parity w ^^ Wreath.parity v)
  have reduce : (∃ g : Moves n m, act w g = v ∧ bit odd g = b) ↔
      ∃ u : Labels n m, ((odd ^^ m.getD false) && negative u.val.toBij) = (d ^^ b) := by
    constructor
    · rintro ⟨⟨p,u⟩,h,rfl⟩
      have e : p = lift w v u := (act_iff ..).mp h
      subst p
      refine ⟨u,?_⟩
      rw [lift_bit]
      simp [d]
    · rintro ⟨u,h⟩
      refine ⟨(lift w v u,u), (act_iff ..).mpr rfl, ?_⟩
      rw [lift_bit,h]
      simp [d]
  rw [reduce,label_bits, result]
  unfold d
  cases cancels n m odd <;> cases (odd && (Wreath.parity w ^^ Wreath.parity v)) <;>
    cases b <;> decide

theorem minimum_signs (w : Sym (2*n)) (m : Option Bool) (odd b : Bool) :
    (∃ g : Moves n m, act w g = Bij.refl _ ∧ bit odd g = b) ↔
      (result n m odd (Wreath.parity w)).allows b = true := by
  simpa [Wreath.parity_one] using signs w (Bij.refl _) m odd b

theorem zero_iff (w : Sym (2*n)) (m : Option Bool) (odd : Bool) :
    result n m odd (Wreath.parity w) = .zero ↔
      ∃ g : Moves n m, act w g = w ∧ bit odd g = true := by
  rw [signs, Bool.xor_self]
  unfold result
  cases cancels n m odd <;> cases odd <;> cases Wreath.parity w <;> decide

end Canon.VectorContraction
