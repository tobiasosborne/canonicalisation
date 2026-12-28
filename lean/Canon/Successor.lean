import Canon.Partitions

/-!
# Streaming integer partitions in descending lexicographic order

`step` computes the next pending list of parts in `Signatures::next`.
`signatures` collects the stream. The independent enumeration from
`Canon.Partitions` is used in the termination proof, never to select a step.
-/

namespace Canon.Successor

open Canon.Partitions

variable {n a b : Nat} {p q r : List Nat}

/-- The initial pending signature, including the empty signature at zero. -/
def first (n : Nat) : List Nat := if n = 0 then [] else [n]

theorem first_partition (n : Nat) : IsPartition n (first n) := by
  cases n <;> simp [first, IsPartition]

theorem le_first (hp : IsPartition n p) : p ≤ first n := by
  cases p with
  | nil => exact List.nil_le _
  | cons k t =>
    obtain ⟨hk, hkn, ht, _⟩ := isPartition_cons.mp hp
    rw [first, ite_eq_right (by omega), List.cons_le_cons_iff]
    rcases Nat.lt_or_eq_of_le hkn with h | rfl
    · exact .inl h
    · refine .inr ⟨rfl, ?_⟩
      cases t with
      | nil => exact List.le_refl _
      | cons x xs =>
        obtain ⟨_, _, _⟩ := isPartition_cons.mp ht
        omega

/-- Fill a surplus with as many copies of the bound as fit, then a nonzero remainder. -/
def fill (b s : Nat) : List Nat :=
  List.replicate (s / b) b ++ if s % b = 0 then [] else [s % b]

private theorem fill_add (hb : 0 < b) (s : Nat) :
    fill b (s + b) = b :: fill b s := by
  simp only [fill, Nat.add_div_right s hb, Nat.add_mod_right, List.replicate_succ,
    List.cons_append]

/-- Largest partition of a given total with every part at most `b`. -/
theorem fill_spec (hb : 0 < b) (s : Nat) :
    IsPartition s (fill b s) ∧ (∀ x ∈ fill b s, x ≤ b) ∧
      ∀ t, IsPartition s t → (∀ x ∈ t, x ≤ b) → t ≤ fill b s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h : s < b
    · have he : fill b s = first s := by
        simp [fill, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, first]
      rw [he]
      exact ⟨first_partition _, fun _ hx =>
        Nat.le_trans ((first_partition _).le_total hx) (Nat.le_of_lt h),
        fun _ ht _ => le_first ht⟩
    · have hbs : b ≤ s := by omega
      obtain ⟨ht, hmax, hbest⟩ := ih (s - b) (by omega)
      have he : fill b s = b :: fill b (s - b) := by
        simpa only [Nat.sub_add_cancel hbs] using fill_add hb (s - b)
      rw [he]
      refine ⟨isPartition_cons.mpr ⟨hb, hbs, ht, hmax⟩,
        List.forall_mem_cons.mpr ⟨Nat.le_refl _, hmax⟩, ?_⟩
      rintro (_ | ⟨k, t⟩) hp hbound
      · exact List.nil_le _
      rw [List.cons_le_cons_iff]
      rcases Nat.lt_or_eq_of_le (List.forall_mem_cons.mp hbound).1 with hlt | rfl
      · exact .inl hlt
      · obtain ⟨_, _, ht', hmax'⟩ := isPartition_cons.mp hp
        exact .inr ⟨rfl, hbest _ ht' hmax'⟩

/-- Process the tail first to select the rightmost pivot. `none` exhausts the stream. -/
def step : List Nat → Option (List Nat)
  | [] => none
  | k :: t =>
    match step t with
    | some u => some (k :: u)
    | none => if 1 < k then some ((k - 1) :: fill (k - 1) (t.length + 1)) else none

theorem step_none_iff : step p = none ↔ ∀ x ∈ p, x ≤ 1 := by
  induction p with
  | nil => simp [step]
  | cons k t ih =>
    rw [step, List.forall_mem_cons, ← ih]
    cases step t <;> simp

/-- At a valid state the terminal signature is exactly the list of `n` ones. -/
theorem step_none_iff_replicate (hp : IsPartition n p) :
    step p = none ↔ p = List.replicate n 1 := by
  rw [step_none_iff]
  constructor
  · intro h
    have he : p = List.replicate p.length 1 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun x hx => Nat.le_antisymm (h x hx) (hp.2.2 x hx)⟩
    have hlen : p.length = n := by
      simpa only [List.sum_replicate_nat, Nat.mul_one, hp.1] using (congrArg List.sum he).symm
    rwa [← hlen]
  · rintro rfl x hx
    exact Nat.le_of_eq (List.mem_replicate.mp hx).2

private theorem step_append (l : List Nat) (hs : step p = some q) :
    step (l ++ p) = some (l ++ q) := by
  induction l with
  | nil => exact hs
  | cons k t ih => rw [List.cons_append, step, ih]; rfl

/-- The slice, resize and optional push at a rightmost pivot in `Signatures::next`. -/
theorem step_at_pivot (l t : List Nat) (ha : 1 < a) (ht : ∀ x ∈ t, x ≤ 1) :
    let parts := l ++ a :: t
    let pivot := l.length
    let part := a - 1
    let surplus := parts.length - pivot
    step parts = some (((parts.take pivot).rightpad (pivot + 1 + surplus / part) part) ++
      if surplus % part = 0 then [] else [surplus % part]) := by
  dsimp only
  have hs : step (a :: t) = some ((a - 1) :: fill (a - 1) (t.length + 1)) := by
    rw [step, step_none_iff.mpr ht, ite_eq_left ha]
  rw [step_append l hs, List.take_left, List.length_append, List.length_cons,
    Nat.add_sub_cancel_left, List.rightpad, Nat.add_assoc, Nat.add_sub_cancel_left,
    Nat.add_comm 1, List.replicate_succ, List.append_assoc]
  rfl

/-- A smaller partition cannot increase the maximum allowed part. -/
private theorem bounded_of_lt (hp : IsPartition n p) (h : p < q)
    (hb : ∀ x ∈ q, x ≤ b) : ∀ x ∈ p, x ≤ b := by
  cases p with
  | nil => simp
  | cons k t =>
    cases q with
    | nil => exact False.elim (List.not_lt_nil _ h)
    | cons a u =>
      have hk := Nat.le_trans (List.left_le_left_of_cons_le_cons (List.le_of_lt h))
        (List.forall_mem_cons.mp hb).1
      exact List.forall_mem_cons.mpr
        ⟨hk, fun _ hx => Nat.le_trans ((isPartition_cons.mp hp).2.2.2 _ hx) hk⟩

/-- With a minimal tail, a smaller partition must lower the head. -/
private theorem below_pivot (hn : 0 < n)
    (hmin : ∀ t, IsPartition (n - a) t → ¬ t < p)
    (hr : IsPartition n r) (hlt : r < a :: p) : 1 < a ∧ ∀ x ∈ r, x ≤ a - 1 := by
  cases r with
  | nil => simp [IsPartition] at hr; omega
  | cons k t =>
    obtain ⟨hk, _, ht, hb⟩ := isPartition_cons.mp hr
    rcases List.cons_lt_cons_iff.mp hlt with h | ⟨rfl, h⟩
    · exact ⟨by omega, List.forall_mem_cons.mpr
        ⟨by omega, fun x hx => Nat.le_trans (hb x hx) (by omega)⟩⟩
    · exact False.elim (hmin t ht h)

/-- A successful step gives the greatest strictly smaller partition.
On exhaustion there is no smaller partition of the same total. -/
theorem step_spec (hp : IsPartition n p) :
    match step p with
    | none => ∀ r, IsPartition n r → ¬ r < p
    | some q => IsPartition n q ∧ q < p ∧ ∀ r, IsPartition n r → r < p → r ≤ q := by
  induction p generalizing n with
  | nil => exact fun _ _ => List.not_lt_nil _
  | cons k t ih =>
    obtain ⟨hk, hkn, ht, hb⟩ := isPartition_cons.mp hp
    specialize ih ht
    rw [step]
    cases hs : step t with
    | some u =>
      rw [hs] at ih
      obtain ⟨hu, hlt, hbest⟩ := ih
      refine ⟨isPartition_cons.mpr ⟨hk, hkn, hu, bounded_of_lt hu hlt hb⟩,
        List.cons_lt_cons_self.mpr hlt, ?_⟩
      rintro (_ | ⟨x, xs⟩) hr h
      · exact List.nil_le _
      rw [List.cons_le_cons_iff]
      rcases List.cons_lt_cons_iff.mp h with hx | ⟨rfl, hxs⟩
      · exact .inl hx
      · exact .inr ⟨rfl, hbest _ (isPartition_cons.mp hr).2.2.1 hxs⟩
    | none =>
      rw [hs] at ih
      have hbound := fun {r} (hr : IsPartition n r) (h : r < k :: t) =>
        below_pivot (Nat.lt_of_lt_of_le hk hkn) ih hr h
      by_cases h : 1 < k
      · have htlen : t.length = n - k := by
          rw [(step_none_iff_replicate ht).mp hs, List.length_replicate]
        have he : fill (k - 1) n = (k - 1) :: fill (k - 1) (t.length + 1) := by
          have hsum : t.length + 1 + (k - 1) = n := by omega
          simpa only [hsum] using fill_add (b := k - 1) (by omega) (t.length + 1)
        obtain ⟨hv, _, hbest⟩ := fill_spec (b := k - 1) (by omega) n
        rw [ite_eq_left h, ← he]
        exact ⟨hv, by rw [he]; exact List.cons_lt_cons_of_lt (by omega),
          fun r hr hlt => hbest r hr (hbound hr hlt).2⟩
      · rw [ite_eq_right h]
        exact fun _ hr hlt => h (hbound hr hlt).1

theorem step_some (hp : IsPartition n p) (hs : step p = some q) :
    IsPartition n q ∧ q < p ∧ ∀ r, IsPartition n r → r < p → r ≤ q := by
  simpa only [hs] using step_spec hp

theorem no_between (hp : IsPartition n p) (hs : step p = some q) :
    ¬ ∃ r, IsPartition n r ∧ q < r ∧ r < p := by
  rintro ⟨r, hr, hqr, hrp⟩
  exact (step_some hp hs).2.2 r hr hrp hqr

theorem step_none (hp : IsPartition n p) (hs : step p = none) :
    ∀ r, IsPartition n r → ¬ r < p := by
  simpa only [hs] using step_spec hp

/-! ## Finite iteration -/

/-- Count the strictly smaller partitions. This measure occurs only in proofs. -/
private def rank (n : Nat) (p : List Nat) : Nat :=
  ((partitions n).filter (fun r => decide (r < p))).length

private theorem rank_lt (hq : IsPartition n q) (h : q < p) : rank n q < rank n p := by
  let below (s : List Nat) := fun r => decide (r < s)
  have he : ((partitions n).filter (below p)).filter (below q) =
      (partitions n).filter (below q) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    by_cases hr : r < q
    · simp [below, hr, List.lt_trans hr h]
    · simp [below, hr]
  change ((partitions n).filter (below q)).length < ((partitions n).filter (below p)).length
  rw [← he, List.length_filter_lt_length_iff_exists]
  exact ⟨q, List.mem_filter.mpr ⟨mem_partitions.mpr hq, decide_eq_true h⟩,
    fun heq => List.lt_irrefl q (of_decide_eq_true heq)⟩

/-- Emit the pending partition before advancing, including the final one. -/
def run (p : List Nat) (hp : IsPartition n p) : List (List Nat) :=
  match hs : step p with
  | none => [p]
  | some q => p :: run q (step_some hp hs).1
termination_by rank n p
decreasing_by exact rank_lt (step_some hp hs).1 (step_some hp hs).2.1

theorem run_none (hp : IsPartition n p) (hs : step p = none) : run p hp = [p] := by
  rw [run]
  split <;> simp_all

theorem run_some (hp : IsPartition n p) (hs : step p = some q) :
    run p hp = p :: run q (step_some hp hs).1 := by
  rw [run]
  split
  · simp_all
  · rename_i r hr
    have eq := Option.some.inj (hr.symm.trans hs)
    subst r
    rfl

/-- From any valid pending state, exactly the partitions at or below it remain. -/
theorem mem_run (hp : IsPartition n p) :
    r ∈ run p hp ↔ IsPartition n r ∧ r ≤ p := by
  induction p, hp using run.induct with
  | case1 p hp hs =>
    rw [run_none hp hs, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨hp, List.le_refl _⟩
    · rintro ⟨hr, hle⟩
      exact (List.le_iff_lt_or_eq.mp hle).resolve_left (step_none hp hs _ hr)
  | case2 p hp q hs ih =>
    obtain ⟨_, hlt, hbest⟩ := step_some hp hs
    rw [run_some hp hs, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hr, hle⟩)
      · exact ⟨hp, List.le_refl _⟩
      · exact ⟨hr, List.le_of_lt (List.lt_of_le_of_lt hle hlt)⟩
    · rintro ⟨hr, hle⟩
      rcases List.le_iff_lt_or_eq.mp hle with h | he
      · exact .inr ⟨hr, hbest r hr h⟩
      · exact .inl he

theorem run_descending (hp : IsPartition n p) : (run p hp).Pairwise (· > ·) := by
  induction p, hp using run.induct with
  | case1 p hp hs => simp [run_none hp hs]
  | case2 p hp q hs ih =>
    rw [run_some hp hs, List.pairwise_cons]
    exact ⟨fun _ hr => List.lt_of_le_of_lt ((mem_run _).mp hr).2 (step_some hp hs).2.1, ih⟩

theorem run_last (hp : IsPartition n p) : (run p hp).getLast? = some (List.replicate n 1) := by
  induction p, hp using run.induct with
  | case1 p hp hs =>
    rw [run_none hp hs, List.getLast?_singleton, (step_none_iff_replicate hp).mp hs]
  | case2 p hp q hs ih => rw [run_some hp hs, List.getLast?_cons, ih]; rfl

/-- All signatures produced by starting with `some (first n)` and iterating `step`. -/
def signatures (n : Nat) : List (List Nat) := run (first n) (first_partition n)

theorem signatures_zero : signatures 0 = [[]] := run_none (first_partition 0) rfl

theorem mem_signatures : p ∈ signatures n ↔ IsPartition n p := by
  rw [signatures, mem_run]
  exact ⟨And.left, fun hp => ⟨hp, le_first hp⟩⟩

theorem signatures_descending (n : Nat) : (signatures n).Pairwise (· > ·) :=
  run_descending (first_partition n)

theorem signatures_nodup (n : Nat) : (signatures n).Nodup := by
  apply (signatures_descending n).imp
  intro a b h he
  subst b
  exact List.lt_irrefl a h

theorem signatures_last (n : Nat) : (signatures n).getLast? = some (List.replicate n 1) :=
  run_last (first_partition n)

/-- Agreement, including multiplicities, with the independent include/exclude enumeration. -/
theorem signatures_perm (n : Nat) : (signatures n).Perm (partitions n) :=
  (List.perm_ext_iff_of_nodup (signatures_nodup n) (partitions_nodup n)).mpr
    fun _ => mem_signatures.trans mem_partitions.symm

end Canon.Successor
