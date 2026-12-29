import Canon.PairVerify

/-!
Every paired wiring admits an accepted certificate. This requires showing
that the position convention for the chosen representative really realises
the prescribed half-lengths, including wraparound for a double edge.
-/

namespace Canon.PairCheck
open Alternating Wiring
open CycleSymmetry (Port Bij left)

variable {n : Nat}

/-- A cover of the right length enumerates each element exactly once. -/
private theorem perm_of_cover {α : Type} [DecidableEq α] {xs ys : List α}
    (nd : xs.Nodup) (len : xs.length = ys.length) (cover : ∀ x ∈ xs, x ∈ ys) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil => have e := List.eq_nil_of_length_eq_zero len.symm; simp [e]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have mem := cover x (by simp)
    refine (List.Perm.cons x (ih tail ?_ ?_)).trans (List.perm_cons_erase mem).symm
    · rw [List.length_erase_of_mem mem, ← len, List.length_cons, Nat.add_sub_cancel]
    · intro a ha
      have ne : a ≠ x := fun e => fresh (e ▸ ha)
      exact (List.mem_erase_of_ne ne).mpr (cover _ (List.mem_cons_of_mem _ ha))

private theorem covers_suffix (pre ks : List Nat) (i : Nat)
    (lo : 2 * pre.sum ≤ i) (hi : i < 2 * (pre ++ ks).sum) :
    i ∈ representative (pre ++ ks) := by
  induction ks generalizing pre with
  | nil => simp only [List.append_nil] at hi; omega
  | cons k ks ih =>
    by_cases inBlock : i < 2 * (pre.sum + k)
    · let j := i / 2 - pre.sum
      have hj : j < k := by unfold j; omega
      by_cases even : i % 2 = 0
      · have e := (representative_get pre ks hj).1
        rw [show 2 * pre.sum + 2 * j = i by unfold j; omega] at e
        exact List.mem_of_getElem? e
      · by_cases last : j + 1 = k
        · have e := (representative_get pre ks (show 0 < k by omega)).2
          rw [ite_eq_left rfl, show 2 * pre.sum + 2 * k - 1 = i by unfold j at *; omega] at e
          exact List.mem_of_getElem? e
        · have e := (representative_get pre ks (show j + 1 < k by omega)).2
          rw [ite_eq_right (Nat.succ_ne_zero _),
            show 2 * pre.sum + 2 * (j + 1) - 1 = i by unfold j; omega] at e
          exact List.mem_of_getElem? e
    · have h : (pre ++ [k]) ++ ks = pre ++ k :: ks := by simp
      rw [← h]
      apply ih
      · simp; omega
      · rwa [h]

theorem representative_perm (ks : List Nat) :
    (representative ks).Perm (List.range (2 * ks.sum)) := by
  apply List.Perm.symm
  apply perm_of_cover List.nodup_range (by rw [representative_length, List.length_range])
  intro i hi
  exact covers_suffix [] ks i (Nat.zero_le i) (List.mem_range.mp hi)

private def edge (i : Nat) (bound : i < n) (b : Bool) : Port n := (⟨i, bound⟩, b)

private theorem maps {w : Raw n} {i j : Nat} {b : Bool} (hi : i < n) (hj : j < n)
    (e : (table w)[2*i + b.toNat]? = some (2*j + b.toNat)) :
    w (edge i hi b) = edge j hj b := by
  apply (numbering n).inj
  apply Fin.ext
  exact Option.some.inj ((table_get w (edge i hi b)).symm.trans e)

/-- On the odd ports, a left step followed by a right step increments
the pair index within its block. -/
private theorem next_edge {w : Raw n} (pre post : List Nat) (k : Nat)
    (ht : table w = representative (pre ++ k :: post))
    (bound : pre.sum + k ≤ n)
    (i j : Nat) (hi : i < k) (hj : j < k)
    (step : j = i + 1 ∨ (i + 1 = k ∧ j = 0)) :
    (matchings w).R ((matchings w).L (edge (pre.sum + i) (by omega) true)) =
      edge (pre.sum + j) (by omega) true := by
  have even : w (edge (pre.sum + i) (by omega) false) = edge (pre.sum + i) (by omega) false := by
    apply maps
    rw [ht, Bool.toNat_false, Nat.add_zero, Nat.mul_add]
    exact (representative_get pre post hi).1
  have odd : w (edge (pre.sum + j) (by omega) true) = edge (pre.sum + i) (by omega) true := by
    apply maps
    rw [ht, Bool.toNat_true, Nat.mul_add, Nat.add_assoc, (representative_get pre post hj).2]
    split <;> congr 1 <;> omega
  apply w.inj
  change w (w.inv (left (w (edge (pre.sum + i) _ false)))) = _
  rw [Bij.right, even, odd]
  rfl

private theorem component {w : Raw n} (pre post : List Nat) (k : Nat) (pos : 0 < k)
    (ht : table w = representative (pre ++ k :: post))
    (bound : pre.sum + k ≤ n) :
    ∃ c : Cycle (matchings w), c.half = k ∧
      ∀ x : Port n, pre.sum ≤ x.1.val → x.1.val < pre.sum + k → x ∈ c.wires := by
  let start : Port n := edge (pre.sum + 0) (by omega) true
  have tour (i : Nat) (hi : i < k) :
      (matchings w).walk start i = edge (pre.sum + i) (by omega) true := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Matchings.walk, ih (by omega)]
      exact next_edge pre post k ht bound i (i+1) (by omega) hi (.inl rfl)
  have closes : (matchings w).walk start k = start := by
    have e := next_edge pre post k ht bound (k-1) 0 (by omega) pos (.inr ⟨by omega, rfl⟩)
    rw [← tour _ (by omega), ← Matchings.walk, show (k - 1).succ = k by omega] at e
    exact e
  have first (i : Nat) (pi : 0 < i) (hi : i < k) :
      (matchings w).walk start i ≠ start := by
    rw [tour i hi]
    intro eq
    have h := congrArg (fun e : Port n => e.1.val) eq
    change pre.sum + i = pre.sum + 0 at h
    omega
  refine ⟨⟨start, k, pos, closes, first⟩, rfl, ?_⟩
  rintro ⟨⟨j,hj⟩,b⟩ lo hi
  change pre.sum ≤ j at lo
  change j < pre.sum + k at hi
  rw [Cycle.mem_wires]
  have lt : j - pre.sum < k := by omega
  refine ⟨j - pre.sum, lt, ?_⟩
  dsimp only
  rw [tour _ lt]
  cases b
  · right
    exact Prod.ext (Fin.ext (Nat.add_sub_of_le lo).symm) rfl
  · left
    exact Prod.ext (Fin.ext (Nat.add_sub_of_le lo).symm) rfl

private theorem suffix_cycles {w : Raw n} (pre ks : List Nat)
    (ht : table w = representative (pre ++ ks))
    (size : pre.sum + ks.sum = n) (pos : ∀ k ∈ ks, 0 < k) :
    ∃ cs : List (Cycle (matchings w)), parts cs = ks ∧
      ∀ x : Port n, pre.sum ≤ x.1.val → x ∈ cs.flatMap Cycle.wires := by
  induction ks generalizing pre with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    intro x h
    simp at size
    omega
  | cons k ks ih =>
    obtain ⟨pk,pks⟩ := List.forall_mem_cons.mp pos
    rw [List.sum_cons] at size
    obtain ⟨c, hc, cover⟩ := component pre ks k pk ht (by omega)
    obtain ⟨cs, he, tail⟩ := ih (pre ++ [k]) (by simpa using ht) (by simp; omega) pks
    refine ⟨c :: cs, ?_, ?_⟩
    · change c.half :: parts cs = k :: ks
      rw [hc,he]
    intro x lo
    rw [List.flatMap_cons, List.mem_append]
    by_cases hi : x.1.val < pre.sum + k
    · exact .inl (cover x lo hi)
    · exact .inr (tail x (by simp; omega))

/-- The prescribed table is a bijection of precisely the requested class. -/
theorem representative_exact {ks : List Nat} (h : Partitions.IsPartition n ks) :
    ∃ v : Raw n, table v = representative ks ∧ signature v = ks := by
  have perm := representative_perm ks
  rw [h.1] at perm
  obtain ⟨v,hv⟩ : ∃ v, readRaw n (representative ks) = some v := by
    rw [readRaw, dite_eq_left perm]
    exact ⟨_, rfl⟩
  have eq := (readRaw_iff.mp hv).symm
  obtain ⟨cs,hcs,cover⟩ := suffix_cycles [] ks (w := v) eq (by simp [h.1]) h.2.2
  have all (x : Port n) := cover x (Nat.zero_le _)
  have length : (ports n).length = (cs.flatMap Cycle.wires).length := by
    rw [ports_length, wires_length, hcs, h.1]
  have nd := (perm_of_cover (ports_nodup n) length (fun x _ => all x)).nodup (ports_nodup n)
  have p := signature_perm (w := v) (cs := cs) ⟨nd,all⟩
  rw [hcs] at p
  refine ⟨v, eq, ?_⟩
  exact List.Perm.eq_of_pairwise (le := (· ≥ ·))
    (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab) (signature_partition v).2.1 h.2.1 p

/-- Completeness for every input, regardless of the choice of transporter. -/
theorem has_certificate (w : Raw n) :
    ∃ c, verify n (table w) c = true := by
  obtain ⟨v, hv, hs⟩ := representative_exact (signature_partition w)
  obtain ⟨a,b,ha⟩ := (signature_eq_iff w v).mp hs.symm
  let c : Claim :=
    { parts := signature w
      image := table v
      positions := table a.symm.toBij
      labels := table b.toBij
      sign := report (signature w) (negative a.symm.toBij)
      stabiliser := Partitions.stabilizerOrder (signature w)
      orbit := Partitions.orbitCount (signature w) }
  refine ⟨c, (verify_iff ..).mpr ⟨w, a.symm, b, rfl, rfl, rfl, (fields_iff ..).mp ?_⟩⟩
  rw [checkFields, decide_eq_true_eq]
  exact ⟨rfl, hv, congrArg table ha.symm, rfl, rfl, rfl⟩

end Canon.PairCheck
