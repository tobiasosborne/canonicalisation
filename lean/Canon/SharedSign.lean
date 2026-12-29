import Canon.SignedImage
import Canon.CompactCoset

/-!
# Recover a visible order and a sign flag from an accepted coset proof

A negative identity fixes every word. Sift it through the certified
stabiliser to distinguish this case from an odd visible symmetry.
-/

namespace Canon.SignedImage

open Composition Chain Open Embedding CosetCheck

variable {l m a : Nat} {H : SignedPerm l m → Prop} {u : Bool}

def strip (l m : Nat) : Hom (group l m) (group l m) :=
  ⟨fun g => {g with negative := false}, fun _ _ => rfl⟩

def bare (l m : Nat) : SignedPerm l m := ⟨Perm.one _, Perm.one _, true⟩

theorem hidden_iff : Hidden (strip l m) SignedPerm.negative H ↔ H (bare l m) := by
  constructor
  · rintro ⟨k, ⟨hk,eq⟩, odd⟩
    have same : k = bare l m := SignedPerm.ext
      (fun i => congrArg (fun g => g.position.push i) eq)
      (fun i => congrArg (fun g => g.label.push i) eq) odd
    exact same ▸ hk
  · exact fun h => ⟨_, ⟨h,rfl⟩,rfl⟩

private theorem kernel_order (s : IsSubgroup (group l m) H) (h : H (bare l m) ↔ u = true) :
    HasOrder ((strip l m).Kernel H) (factor u) := by
  have classify (g) (hg : (strip l m).Kernel H g) :
      g = (group l m).one ∨ g = bare l m := by
    have left := fun i => congrArg (fun p => p.position.push i) hg.2
    have right := fun i => congrArg (fun p => p.label.push i) hg.2
    cases e : g.negative
    · exact .inl (SignedPerm.ext left right e)
    · exact .inr (SignedPerm.ext left right e)
  cases u with
  | false =>
    apply ((strip l m).kernel_subgroup s).order_one
    intro g hg
    exact (classify g hg).resolve_right (fun eq => Bool.false_ne_true (h.mp (eq ▸ hg.1)))
  | true =>
    have ne : (group l m).one ≠ bare l m :=
      fun eq => Bool.false_ne_true (congrArg SignedPerm.negative eq)
    refine ⟨[(group l m).one, bare l m], by simp [ne], fun g => ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro (rfl | rfl); exact ⟨s.one,rfl⟩; exact ⟨h.mpr rfl,rfl⟩, classify g⟩

private theorem unique_list {X : Type} [DecidableEq X] (xs : List X) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a t =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], unique_list _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem base (s : IsSubgroup (group l m) H) (size : HasOrder H a)
    (h : H (bare l m) ↔ u = true) :
    Summary (strip l m) SignedPerm.negative H (a / factor u) u := by
  refine ⟨s,negative_mul,?_,hidden_iff.trans h⟩
  obtain ⟨gs,nd,mem,len⟩ := size
  let ys := (gs.map (strip l m).map).eraseDups
  have count : HasOrder ((strip l m).Image H) ys.length := by
    refine ⟨ys,unique_list _,?_,rfl⟩
    intro g
    simp only [ys,List.mem_eraseDups,List.mem_map,mem,Hom.Image]
  have ord := (strip l m).extension_order s count (kernel_order s h)
  have pos : 0 < factor u := by cases u <;> decide
  rw [HasOrder.unique (H := H) (m := a) ⟨gs, nd, mem, len⟩ ord, Nat.mul_div_cancel _ pos]
  exact count

variable {p : Problem} {q : CompactCoset.Proof p.n p.m} {counts : Counts}

/-- This extra check only needs the second chain. -/
def shared (q : CompactCoset.Proof l m) : Option Bool :=
  (ChainProof.certify (pointAction l m) CompactCoset.materialize q.claim.fixers q.fixerChain).map
    fun levels => sift (pointAction l m) levels (bare l m)

theorem shared_exact (v : CosetCheck.Verified p q.claim counts) (pass : shared q = some u) :
    Summary (strip p.n p.m) SignedPerm.negative (allowed v.valid) (counts.groupOrder / factor u) u ∧
    Summary (strip p.n p.m) SignedPerm.negative
      (stabiliser (validWordAction p.n p.m) (allowed v.valid) (input v.valid))
      (counts.stabiliserOrder / factor u) u := by
  obtain ⟨levels, valid, rfl⟩ := Option.map_eq_some_iff.mp pass
  have chain := ChainProof.certify_valid CompactCoset.materialize_eq valid
  have sub := Coset.generated_subgroup (group p.n p.m) (encodeAll v.valid.2)
  have eq := chain.sift_iff (Coset.generated_subgroup _ _) (bare p.n p.m)
  rw [v.exact.stabiliser] at eq
  refine ⟨base sub v.groupOrder ?_, base (sub.stabiliser _ _) v.stabiliserOrder eq.symm⟩
  rw [eq]
  refine ⟨fun h => ⟨h,?_⟩, fun h => h.1⟩
  exact (validWordAction p.n p.m).act_one (input v.valid)

def projectedSize (a n : Nat) (u : Bool) : Nat :=
  (a / factor u)^n * CycleSymmetry.factorial n * factor (decide (0 < n) && u)

theorem power_order (v : CosetCheck.Verified p q.claim counts) (pass : shared q = some u)
    (n : Nat) (e : Bool) :
    HasOrder (Image (visible (strip p.n p.m) n) (Wreath.sign SignedPerm.negative e)
      (Wreath.Copies (allowed v.valid) n)) (projectedSize counts.groupOrder n u) ∧
    HasOrder (Image (visible (strip p.n p.m) n) (Wreath.sign SignedPerm.negative e)
      (stabiliser (Wreath.action (validWordAction p.n p.m) n) (Wreath.Copies (allowed v.valid) n)
        (fun _ => input v.valid))) (projectedSize counts.stabiliserOrder n u) := by
  obtain ⟨total, fix⟩ := shared_exact v pass
  rw [Wreath.stabiliser_eq]
  exact ⟨(total.power n e).order, (fix.power n e).order⟩

end Canon.SignedImage
