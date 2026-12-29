import Canon.Quartic.Directory
import Canon.Quartic.Sparse

/-! Separating a pair of finite sums on a certified basis by an actual
rational functional satisfying the relations on mate words. -/
namespace Canon.Quartic.Sparse

open Canon.QuarticCheck
open Compact (Claim Complete Curved element indices indices_nodup mem_indices)
variable {n : Nat} {cs : List Claim} {M : Fin cs.length → Matching n}

def value (wiring : Fin cs.length → Matching n) (xs : Store (Compact.Index cs))
    (f : Matching n → Rat) : Rat :=
  lsum (indices cs) fun i => get i xs * element wiring i f

/-- Each basis coefficient is a permitted probe on the space of
contractions. This uses the global theorem, including its wiring. -/
theorem dual_probe (ok : Complete cs M) (p : Compact.Index cs) :
    ∃ f, Curved f ∧ ∀ xs, value M xs f = get p xs := by
  obtain ⟨b,hb,delta⟩ := ok.basis.dual
  refine ⟨b p,hb p,fun xs => ?_⟩
  rw [value, lsum_single (indices_nodup cs) (mem_indices p) fun i _ ne => by
    rw [delta, ite_eq_right ne]; grind, delta, ite_eq_left rfl]
  grind

/-- A reported mismatch constructs a witness which reads off exactly the
two conflicting numbers, including a zero at an absent position. -/
theorem separates (ok : Complete cs M) {xs ys : Store (Compact.Index cs)}
    {p : Compact.Index cs} (h : separate xs ys = some p) :
    ∃ f, Curved f ∧ value M xs f = get p xs ∧ value M ys f = get p ys ∧
      value M xs f ≠ value M ys f := by
  obtain ⟨f,hf,read⟩ := dual_probe ok p
  exact ⟨f,hf,read xs,read ys,by rw [read,read]; exact witness h⟩

theorem equal_iff (ok : Complete cs M) (xs ys : Store (Compact.Index cs)) :
    separate xs ys = none ↔ ∀ f, Curved f → value M xs f = value M ys f := by
  constructor
  · intro h f _
    exact lsum_congr fun i _ => by rw [identity.mp h i]
  · intro eq
    apply identity.mpr
    intro p
    obtain ⟨f,hf,read⟩ := dual_probe ok p
    rw [← read, ← read, eq f hf]

/-- Every finite list of weighted raw contractions has unique coefficients
on this same basis, including the empty list or a repeated mate word. -/
theorem raw_expansion (ok : Complete cs M) (xs : List (Rat × Matching n)) :
    ∃ a : Compact.Index cs → Rat,
      (∀ f, Curved f → (lsum xs fun x => x.1 * f x.2) =
        lsum (indices cs) fun i => a i * element M i f) ∧
      ∀ a' : Compact.Index cs → Rat, (∀ f, Curved f →
        (lsum xs fun x => x.1 * f x.2) = lsum (indices cs) fun i => a' i * element M i f) →
        a' = a :=
  ok.basis.expand (Compact.curved_subspace n) (Compact.element_linear M)
    (indices_nodup cs) mem_indices (Compact.linear_sum xs Prod.fst Prod.snd)

end Canon.Quartic.Sparse
