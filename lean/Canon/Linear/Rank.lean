import Canon.Linear.Basis

/-!
# Exact dimensions from independent members and a vanishing test

A relation in the kernel of a proposed substitution is determined by
its pivot coefficients. Thus as many independent members of the span
as pivots suffice. No assumption of exact rank is an input.
-/
namespace Canon.Linear
open QuarticCheck Quartic.Compact

variable {n : Nat} {T : Table} {S : List Row} {r : Row} {a : Form}

def Kernel (n : Nat) (T : Table) (a : Form) :=
  ∀ f, a f = lsum (pivots n T) fun i => a (unit i) * defect T i f

theorem Kernel.space (n : Nat) (T : Table) : Subspace (Kernel n T) where
  zero f := (lsum_eq_zero fun _ _ => by grind).symm
  add {a b} ha hb f := by
    change a f + b f = _
    rw [ha f, hb f, ← lsum_add]
    exact lsum_congr fun _ _ => by grind
  smul q {a} h f := by
    change q * a f = _
    rw [h f, ← lsum_mul]
    exact lsum_congr fun _ _ => by grind

theorem Kernel.detect (h : Kernel n T a) (hz : ∀ i ∈ pivots n T, a (unit i) = 0) :
    ∀ f, a f = 0 := fun f => (h f).trans <| lsum_eq_zero fun i hi => by rw [hz i hi]; grind

theorem columns (n : Nat) (T : Table) :
    (pivots n T ++ free n T).Perm (List.range n) := by
  have e : (fun i : Nat => !T[i]?.isSome) = (fun i : Nat => T[i]?.isNone) := by
    funext i; simp
  simpa only [e,pivots,free] using List.filter_append_perm (fun i : Nat => T[i]?.isSome) (List.range n)

theorem Kernel.row (hr : Bounded n r) (hz : ∀ f, eval r (lift T f) = 0) :
    Kernel n T (eval r) := by
  let l := pivots n T ++ free n T
  have nd : l.Nodup := (columns n T).symm.nodup List.nodup_range
  have mem : ∀ t ∈ r, t.1 ∈ l := fun t ht => (columns n T).mem_iff.mpr (List.mem_range.mpr (hr t ht))
  intro f
  calc
    eval r f = eval r f + (-1) * eval r (lift T f) := by rw [hz]; grind
    _ = lsum l (fun i => coeff r i * defect T i f) := by
      rw [eval_sum nd mem, eval_sum nd mem, ← lsum_mul, ← lsum_add]
      exact lsum_congr fun _ _ => by unfold defect; grind
    _ = _ := by
      rw [show l = _ from rfl, lsum_append, lsum_eq_zero (l := free n T) fun i hi => by
        rw [defect, lift_free (mem_free.mp hi).2]; grind, Rat.add_zero]
      rfl

theorem Kernel.of_span (bound : ∀ r ∈ S, Bounded n r) (models : ∀ f, Models S (lift T f))
    (h : Span S a) : Kernel n T a := by
  induction h with
  | row mem => exact .row (bound _ mem) fun f => models f _ mem
  | zero => exact (Kernel.space n T).zero
  | add _ _ h k => exact (Kernel.space n T).add h k
  | smul q _ h => exact (Kernel.space n T).smul q h

theorem pivot_nodup (n : Nat) (T : Table) : (pivots n T).Nodup :=
  List.nodup_range.filter _

theorem Kernel.member (shape : Reduced n T) (j : Nat) : Kernel n T (defect T j) := by
  intro f
  by_cases hj : T[j]? = none
  · have z (g : Values) : defect T j g = 0 := by rw [defect, lift_free hj]; grind
    rw [z, lsum_eq_zero fun i _ => by rw [z]; grind]
  · have mem := shape.pivot hj
    rw [lsum_single (pivot_nodup n T) mem fun i hi ne => by
      rw [shape.defect_unit (mem_pivots.mp hi).2, ite_eq_right ne]; grind,
      shape.defect_unit hj, ite_eq_left rfl, Rat.one_mul]

theorem Exact.rank (h : Exact n S T) (bound : ∀ r ∈ S, Bounded n r) :
    HasDim (Span S) (pivots n T).length := by
  refine HasDim.of_list (pivot_nodup n T) (defect T) (fun i _ => h.derived i)
    (fun a ha => ⟨fun i => a (unit i), Kernel.of_span bound h.models ha⟩) ?_
  intro a hz i hi
  have e := hz (unit i)
  have p := h.shape.defect_unit (mem_pivots.mp hi).2
  rw [lsum_single (pivot_nodup n T) hi fun j _ ne => by
    rw [p, ite_eq_right (Ne.symm ne)]; grind, p, ite_eq_left rfl, Rat.mul_one] at e
  exact e

/-- Adding another kernel member to a full independent list gives
a dependence whose coefficient on the extra member cannot vanish. -/
theorem fill {u : Fin (pivots n T).length → Form}
    (hu : ∀ i, Span S (u i))
    (indep : ∀ x, (∀ f, comb x u f = 0) → ∀ i, x i = 0)
    (inc : ∀ b, Span S b → Kernel n T b)
    (ha : Kernel n T a) : Span S a := by
  let p := pivots n T
  let d := p.length
  let v : Fin (d+1) → Form := Fin.cases a u
  let c (j : Fin d) := unit p[j]
  obtain ⟨x, ⟨j, _, hj⟩, zero⟩ := kernel_nonzero d (fun i k => v k (c i))
    (List.finRange (d + 1)) (List.nodup_finRange _) (by simp)
  have inside (i : Fin (d+1)) : Kernel n T (v i) := by
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact inc _ (hu i)
  have mem : Kernel n T (comb x v) := (Kernel.space n T).sum _ x fun i _ => inside i
  have all := mem.detect fun i hi => by
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hi
    exact (lsum_congr (l := List.finRange (d + 1)) (g := fun j => v j (c k) * x j)
      fun _ _ => Rat.mul_comm _ _).trans (zero k)
  let y (i : Fin d) := x i.succ
  have split (f : Values) : x 0 * a f + comb y u f = 0 := by
    have := all f
    rw [comb, List.finRange_succ, lsum_cons, lsum_map] at this
    exact this
  have nz : x 0 ≠ 0 := by
    intro z
    have hy := indep y fun f => by have := split f; rw [z] at this; grind
    cases j using Fin.cases with
    | zero => exact hj z
    | succ j => exact hj (hy j)
  have hy : Span S (comb y u) := (Span.subspace S).sum _ y fun i _ => hu i
  refine Eq.mp (congrArg (Span S) ?_) (hy.smul (-(x 0)⁻¹))
  funext f
  have := split f
  have := Rat.inv_mul_cancel _ nz
  grind

theorem exact_of_independent (shape : Reduced n T) (bound : ∀ r ∈ S, Bounded n r)
    (models : ∀ f, Models S (lift T f)) {u : Fin (pivots n T).length → Form}
    (hu : ∀ i, Span S (u i)) (indep : ∀ x, (∀ f, comb x u f = 0) → ∀ i, x i = 0) :
    Exact n S T :=
  ⟨shape, models, fun j => fill hu indep (fun _ => Kernel.of_span bound models)
    (Kernel.member shape j)⟩

end Canon.Linear
