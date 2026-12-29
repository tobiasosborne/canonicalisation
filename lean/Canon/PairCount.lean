import Canon.QuarticCheck.Count
import Canon.QuarticCounts.Matchings

/-!
# Counting perfect matchings on a finite set

A labelling gives the pairs an order and chooses one first point in every
pair. The uniform fibres of the forgetful map account for both choices.
-/

namespace Canon.QuarticCheck

open CycleSymmetry (Bij Size Port left)
open QuarticCounts (Matching)

/-- The product of the first `k` odd numbers. -/
def oddProduct : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddProduct k

theorem oddProduct_spec (m : Nat) :
    oddProduct m * Partitions.boundaryOrder m = Partitions.factorial (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Partitions.factorial, Partitions.factorial, ← ih,
      oddProduct, Partitions.boundaryOrder, Partitions.boundaryOrder, Partitions.factorial,
      Nat.pow_succ]
    grind

variable {α : Type} {m : Nat}

private def mateOf (e : Bij α (Port m)) : Matching α where
  mate s := e.inv (left (e s))
  invol s := by
    rw [e.right, show left (left (e s)) = e s by simp [left], e.left]
  free s h := by
    have := congrArg e.toFun h
    rw [e.right] at this
    simp [left, Prod.ext_iff] at this

/-- All fixed-point-free involutions on any set of cardinality `2 * m`. -/
theorem mate_size (hα : Size α (2 * m)) : Size (Matching α) (oddProduct m) := by
  obtain ⟨xs, dis, all, len⟩ := Size.enumerate hα
  obtain ⟨a⟩ := hα
  obtain ⟨b⟩ := CycleSymmetry.Size.prod (CycleSymmetry.Size.fin m) CycleSymmetry.Size.bool
  rw [Nat.mul_comm m 2] at b
  let e0 : Bij α (Port m) := a.trans b.symm
  have source : Size (Bij α (Port m)) (Partitions.factorial (2 * m)) :=
    CycleSymmetry.Size.via
      ⟨fun e => e0.symm.trans e, fun w => e0.trans w,
        fun e => Bij.ext fun s => congrArg e.toFun (e0.left s),
        fun w => Bij.ext fun s => congrArg w.toFun (e0.right s)⟩ (Wiring.raw_order m)
  have fibre (e : Bij α (Port m)) :
      Size { f : Bij α (Port m) // mateOf f = mateOf e } (Partitions.boundaryOrder m) := by
    refine CycleSymmetry.Size.via ?_ (Wiring.boundary_order m)
    refine
      { toFun f :=
          let a := e.symm.trans f.val
          have h (x : Port m) : f.val (e.inv (left x)) = left (f.val (e.inv x)) := by
            have := congrArg (fun M : Matching α => M.mate (e.inv x)) f.property
            unfold mateOf at this
            simp only [e.right] at this
            rw [← this, f.val.right]
          ⟨a, h, h⟩
        inv a := ⟨e.trans a.toBij, Matching.ext fun s => by
          change e.inv (a.inv (left (a (e s)))) = e.inv (left (e s))
          rw [← a.mapL, a.left]⟩
        left f := Subtype.ext (Bij.ext fun s => congrArg f.val.toFun (e.left s))
        right a := CycleSymmetry.Auto.ext fun x => congrArg a.toFun (e.right x) }
  obtain ⟨r, hr, count⟩ := Size.image mateOf source fibre
  have pos : 0 < Partitions.boundaryOrder m := by
    obtain ⟨e⟩ := Wiring.boundary_order m
    exact (e (.one _ _)).pos
  have : r = oddProduct m := Nat.eq_of_mul_eq_mul_right pos (count.trans (oddProduct_spec _).symm)
  subst this
  have onto (M : Matching α) : ∃ e : Bij α (Port m), mateOf e = M := by
    obtain ⟨a, ha⟩ := Wiring.label_pairs M.mate M.invol M.free dis all len
    exact ⟨a, Matching.ext fun s => by
      change a.inv (left (a s)) = _
      rw [← ha, a.left]⟩
  exact CycleSymmetry.Size.via ⟨fun M => ⟨M, onto M⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩ hr

end Canon.QuarticCheck
