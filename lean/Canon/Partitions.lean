import Std

/-!
# Integer partitions for the paired-port calculation

This module counts lists of component sizes. Interpreting them as orbits, the
parity test as a character test and the product as a group order requires the
separate results about the action on wirings.
-/

namespace Canon.Partitions

/-- Parts are positive and in nonincreasing order. Repetitions are allowed. -/
def IsPartition (n : Nat) (parts : List Nat) : Prop :=
  parts.sum = n ∧ parts.Pairwise (· ≥ ·) ∧ ∀ k ∈ parts, 0 < k

variable {n k : Nat} {parts : List Nat}

theorem isPartition_cons :
    IsPartition n (k :: parts) ↔
      0 < k ∧ k ≤ n ∧ IsPartition (n - k) parts ∧ ∀ x ∈ parts, x ≤ k := by
  simp only [IsPartition, List.sum_cons, List.pairwise_cons, List.forall_mem_cons]
  constructor
  · rintro ⟨hs, ⟨hb, ho⟩, hp, ht⟩
    exact ⟨hp, by omega, ⟨by omega, ho, ht⟩, hb⟩
  · rintro ⟨hp, hk, ⟨hs, ho, ht⟩, hb⟩
    exact ⟨by omega, ⟨hb, ho⟩, hp, ht⟩

theorem IsPartition.le_total (hp : IsPartition n parts) (hk : k ∈ parts) : k ≤ n := by
  cases parts with
  | nil => simp at hk
  | cons a t =>
    obtain ⟨_, ha, _, hb⟩ := isPartition_cons.mp hp
    rcases List.mem_cons.mp hk with rfl | ht
    · exact ha
    · exact Nat.le_trans (hb _ ht) ha

/-- Include the current maximum once, leaving it available, or exclude it. -/
private def bounded : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | n + 1, b + 1 =>
    if b ≤ n then
      (bounded (n - b) (b + 1)).map ((b + 1) :: ·) ++ bounded (n + 1) b
    else bounded (n + 1) b
termination_by n b => n + b
decreasing_by all_goals omega

private theorem mem_bounded {b : Nat} :
    parts ∈ bounded n b ↔ IsPartition n parts ∧ ∀ x ∈ parts, x ≤ b := by
  induction n, b using bounded.induct generalizing parts with
  | case1 b =>
    cases parts with
    | nil => simp [bounded, IsPartition]
    | cons a t => simp [bounded, isPartition_cons]; omega
  | case2 n =>
    cases parts with
    | nil => simp [bounded, IsPartition]
    | cons a t => simp [bounded, isPartition_cons]; omega
  | case3 n b h take skip =>
    rw [bounded, ite_eq_left h, List.mem_append, List.mem_map, skip]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨hp, hb⟩)
      · obtain ⟨hp, hb⟩ := take.mp ht
        exact ⟨isPartition_cons.mpr
            ⟨Nat.succ_pos _, Nat.succ_le_succ h, by simpa using hp, hb⟩,
          List.forall_mem_cons.mpr ⟨Nat.le_refl _, hb⟩⟩
      · exact ⟨hp, fun x hx => Nat.le_succ_of_le (hb x hx)⟩
    · rintro ⟨hp, hb⟩
      cases parts with
      | nil => simp [IsPartition] at hp
      | cons a t =>
        obtain ⟨_, _, ht, hmax⟩ := isPartition_cons.mp hp
        have ha := (List.forall_mem_cons.mp hb).1
        by_cases he : a = b + 1
        · subst a
          exact .inl ⟨t, take.mpr ⟨by simpa using ht, hmax⟩, rfl⟩
        · have hab : a ≤ b := by omega
          exact .inr ⟨hp, List.forall_mem_cons.mpr
            ⟨hab, fun x hx => Nat.le_trans (hmax x hx) hab⟩⟩
  | case4 n b h skip =>
    rw [bounded, ite_eq_right h, skip]
    exact ⟨fun ⟨hp, hb⟩ => ⟨hp, fun x hx => Nat.le_succ_of_le (hb x hx)⟩,
      fun ⟨hp, _⟩ => ⟨hp, fun _ hx => Nat.le_trans (hp.le_total hx) (by omega)⟩⟩

private theorem nodup_map {α β : Type} {xs : List α} {f : α → β}
    (hf : Function.Injective f) (h : xs.Nodup) : (xs.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun ne eq => ne (hf eq)) h

private theorem bounded_nodup (n b : Nat) : (bounded n b).Nodup := by
  induction n, b using bounded.induct with
  | case1 | case2 => simp [bounded]
  | case3 n b h take skip =>
    rw [bounded, ite_eq_left h, List.nodup_append]
    refine ⟨nodup_map (fun _ _ he => (List.cons.inj he).2) take, skip, ?_⟩
    rintro x hx y hy rfl
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.not_succ_le_self b ((mem_bounded.mp hy).2 _ List.mem_cons_self)
  | case4 n b h skip => rwa [bounded, ite_eq_right h]

private theorem bounded_length (n b : Nat) :
    (bounded (n + 1) (b + 1)).length = (bounded (n + 1) b).length +
      (if b ≤ n then (bounded (n - b) (b + 1)).length else 0) := by
  rw [bounded]
  split <;> simp [Nat.add_comm]

/-- Enumerate each partition of `n` exactly once, starting with the largest head. -/
def partitions (n : Nat) : List (List Nat) := bounded n n

theorem partitions_zero : partitions 0 = [[]] := by rw [partitions, bounded]

theorem mem_partitions : parts ∈ partitions n ↔ IsPartition n parts := by
  rw [partitions, mem_bounded]
  exact ⟨And.left, fun hp => ⟨hp, fun _ hx => hp.le_total hx⟩⟩

theorem partitions_nodup (n : Nat) : (partitions n).Nodup := bounded_nodup n n

/-- A list of positive sizes in any order has one representative in the enumeration. -/
theorem unique_partition (hs : parts.sum = n) (hp : ∀ k ∈ parts, 0 < k) :
    ∃ p ∈ partitions n, p.Perm parts ∧ ∀ q ∈ partitions n, q.Perm parts → q = p := by
  let le := fun a b : Nat => decide (a ≥ b)
  have hperm := List.mergeSort_perm parts le
  have ho : (parts.mergeSort le).Pairwise (· ≥ ·) := by
    apply List.Pairwise.imp (R := fun a b => le a b = true) (fun h => of_decide_eq_true h)
    apply List.pairwise_mergeSort <;> simp [le] <;> omega
  refine ⟨_, mem_partitions.mpr ⟨hperm.sum_nat.trans hs, ho, ?_⟩, hperm, ?_⟩
  · exact fun k hk => hp k (hperm.mem_iff.mp hk)
  · intro q hq h
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab)
      (mem_partitions.mp hq).2.1 ho (h.trans hperm.symm)

/-! ## Filtering and halving -/

/-- The parity condition on component sizes. -/
def survives (parts : List Nat) : Bool := parts.all (fun k => k % 2 == 0)

theorem survives_iff : survives parts = true ↔ ∀ k ∈ parts, k % 2 = 0 := by
  simp [survives, List.all_eq_true]

/-- The one-component condition on a partition. -/
def connected (parts : List Nat) : Bool := parts.length == 1

theorem connected_iff : connected parts = true ↔ parts.length = 1 := by
  simp [connected]

theorem mem_connected :
    parts ∈ (partitions n).filter connected ↔ 0 < n ∧ parts = [n] := by
  rw [List.mem_filter, mem_partitions, connected_iff, List.length_eq_one_iff]
  constructor
  · rintro ⟨hp, k, rfl⟩
    simp [IsPartition] at hp
    exact ⟨hp.1 ▸ hp.2, by rw [hp.1]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨by simp [IsPartition, h], n, rfl⟩

def double (parts : List Nat) : List Nat := parts.map (2 * ·)
def halve (parts : List Nat) : List Nat := parts.map (· / 2)

theorem halve_double (parts : List Nat) : halve (double parts) = parts := by
  simp [halve, double, List.map_map, Function.comp_def]

theorem double_halve (h : survives parts = true) : double (halve parts) = parts := by
  rw [double, halve, List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id parts)
  intro k hk
  exact Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.mpr (survives_iff.mp h k hk))

theorem survives_double (parts : List Nat) : survives (double parts) = true := by
  rw [survives_iff]
  intro k hk
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
  simp

theorem sum_double (parts : List Nat) : (double parts).sum = 2 * parts.sum := by
  induction parts with
  | nil => rfl
  | cons k t ih =>
    change 2 * k + (double t).sum = 2 * (k + t.sum)
    rw [ih, Nat.mul_add]

theorem isPartition_double_iff :
    IsPartition (2 * n) (double parts) ↔ IsPartition n parts := by
  rw [IsPartition, sum_double, IsPartition, double, List.pairwise_map]
  have h : 0 < 2 := by decide
  simp [Nat.mul_left_cancel_iff h, Nat.mul_le_mul_left_iff h]

/-- Doubling gives exactly the surviving partitions, with multiplicities preserved. -/
theorem surviving_partitions (n : Nat) :
    ((partitions (2 * n)).filter survives).Perm ((partitions n).map double) := by
  have hinj : Function.Injective double := by
    intro p q he
    simpa only [halve_double] using congrArg halve he
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter survives (partitions_nodup _))
    (nodup_map hinj (partitions_nodup _))).mpr
  intro p
  rw [List.mem_filter, mem_partitions, List.mem_map]
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨halve p, mem_partitions.mpr (isPartition_double_iff.mp ?_), double_halve hs⟩
    rwa [double_halve hs]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨isPartition_double_iff.mpr (mem_partitions.mp hq), survives_double q⟩

theorem count_surviving (n : Nat) :
    ((partitions (2 * n)).filter survives).length = (partitions n).length := by
  simpa using (surviving_partitions n).length_eq

/-! ## Multiplicities and the arithmetic of the proposed orbit sizes -/

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Identify an independently defined factorial from its two recurrence equations. -/
theorem factorial_unique (f : Nat → Nat) (hz : f 0 = 1)
    (hs : ∀ n, f (n + 1) = (n + 1) * f n) : factorial = f := by
  funext n
  induction n with
  | zero => exact hz.symm
  | succ n ih => rw [factorial, hs, ih]

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem sizes_nodup (parts : List Nat) : parts.eraseDups.Nodup := by
  cases parts with
  | nil => simp
  | cons a t =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], sizes_nodup _⟩
termination_by parts.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Take one factor per distinct size, counting occurrences in the original list. -/
def stabilizerOrder (parts : List Nat) : Nat :=
  (parts.eraseDups.map fun k => (2 * k) ^ parts.count k * factorial (parts.count k)).prod

/-- Any duplicate-free enumeration of the sizes gives the same product. -/
theorem stabilizerOrder_eq {sizes : List Nat} (hd : sizes.Nodup)
    (hm : ∀ k, k ∈ sizes ↔ k ∈ parts) :
    stabilizerOrder parts =
      (sizes.map fun k => (2 * k) ^ parts.count k * factorial (parts.count k)).prod := by
  have h : parts.eraseDups.Perm sizes :=
    (List.perm_ext_iff_of_nodup (sizes_nodup _) hd).mpr
      fun k => List.mem_eraseDups.trans (hm k).symm
  exact (h.map _).prod_nat

/-- The same product over all sizes from 1 to n, including sizes of multiplicity zero. -/
theorem stabilizerOrder_ofFn (hp : IsPartition n parts) :
    stabilizerOrder parts = (List.ofFn fun i : Fin n =>
      (2 * (i.val + 1)) ^ parts.count (i.val + 1) * factorial (parts.count (i.val + 1))).prod := by
  let sizes := List.ofFn fun i : Fin n => i.val + 1
  let present := fun k => decide (k ∈ parts)
  let factor := fun k => (2 * k) ^ parts.count k * factorial (parts.count k)
  have hd : sizes.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [sizes, Nat.ne_of_lt hij]
  have hm : ∀ k, k ∈ sizes.filter present ↔ k ∈ parts := by
    intro k
    simp only [List.mem_filter, present, decide_eq_true_eq]
    refine ⟨And.right, fun hk => ⟨?_, hk⟩⟩
    have hpos := hp.2.2 k hk
    have hle := hp.le_total hk
    exact List.mem_ofFn.mpr ⟨⟨k - 1, by omega⟩, Nat.sub_add_cancel hpos⟩
  have drop (xs : List Nat) :
      ((xs.filter present).map factor).prod = (xs.map factor).prod := by
    induction xs with
    | nil => rfl
    | cons k ks ih =>
      by_cases hk : k ∈ parts
      · rw [List.filter_cons_of_pos (show present k = true from decide_eq_true hk)]
        simp only [List.map_cons, List.prod_cons, ih]
      · have hone : factor k = 1 := by simp [factor, List.count_eq_zero.mpr hk, factorial]
        rw [List.filter_cons_of_neg (show ¬present k = true by simp [present, hk])]
        simp only [List.map_cons, List.prod_cons, ih, hone, Nat.one_mul]
  rw [stabilizerOrder_eq (List.Pairwise.filter present hd) hm, drop, List.map_ofFn]
  rfl

/-- Reordering sizes preserves both filters and the multiplicity product. -/
theorem perm_invariant {other : List Nat} (h : parts.Perm other) :
    survives parts = survives other ∧ connected parts = connected other ∧
      stabilizerOrder parts = stabilizerOrder other := by
  refine ⟨h.all_eq, by rw [connected, connected, h.length_eq], ?_⟩
  rw [stabilizerOrder_eq (sizes_nodup other) (fun _ => List.mem_eraseDups.trans h.symm.mem_iff)]
  simp only [stabilizerOrder, h.count_eq]

theorem stabilizerOrder_pos (hp : IsPartition n parts) : 0 < stabilizerOrder parts := by
  unfold stabilizerOrder
  have h : ∀ k ∈ parts.eraseDups, 0 < k := fun k hk => hp.2.2 k (List.mem_eraseDups.mp hk)
  generalize parts.eraseDups = sizes at h ⊢
  induction sizes with
  | nil => exact Nat.zero_lt_one
  | cons k ks ih =>
    obtain ⟨hk, ht⟩ := List.forall_mem_cons.mp h
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by decide) hk))
      (factorial_pos _)) (ih ht)

/-- The one-side order used in the paired-port formula. -/
def boundaryOrder (n : Nat) : Nat := 2 ^ n * factorial n

/-- Natural division. Exactness for every partition of ten is proved below. -/
def orbitCount (parts : List Nat) : Nat :=
  boundaryOrder parts.sum ^ 2 / stabilizerOrder parts

/-! ## Kernel checks for ten pairs per side -/

private theorem counts_by_bound :
    ((List.range 11).map fun b => (bounded 10 b).length) =
      [0, 1, 6, 14, 23, 30, 35, 38, 40, 41, 42] ∧
    ((List.range 6).map fun b => (bounded 5 b).length) = [0, 1, 3, 5, 6, 7] := by
  decide +kernel

theorem count_partitions_ten : (partitions 10).length = 42 := by decide +kernel

theorem count_partitions_five : (partitions 5).length = 7 := by decide +kernel

theorem count_surviving_ten :
    ((partitions 10).filter survives).length = 7 := by decide +kernel

theorem count_connected_ten :
    ((partitions 10).filter connected).length = 1 := by decide +kernel

theorem count_connected_surviving_ten :
    (((partitions 10).filter survives).filter connected).length = 1 := by decide +kernel

theorem survivors_ten :
    (partitions 10).filter survives =
      [[10], [8, 2], [6, 4], [6, 2, 2], [4, 4, 2], [4, 2, 2, 2], [2, 2, 2, 2, 2]] := by
  decide +kernel

/-- Even the order of one side is a multiple of each of the 42 products. -/
theorem stabilizerOrder_dvd_boundary_ten (hp : IsPartition 10 parts) :
    stabilizerOrder parts ∣ boundaryOrder 10 := by
  have h : (partitions 10).all (fun p => boundaryOrder 10 % stabilizerOrder p == 0) = true :=
    by decide +kernel
  exact Nat.dvd_iff_mod_eq_zero.mpr (eq_of_beq
    (List.all_eq_true.mp h parts (mem_partitions.mpr hp)))

theorem stabilizerOrder_dvd_ten (hp : IsPartition 10 parts) :
    stabilizerOrder parts ∣ (2 ^ 10 * factorial 10) ^ 2 := by
  rw [Nat.pow_two]
  exact Nat.dvd_mul_right_of_dvd (stabilizerOrder_dvd_boundary_ten hp) _

theorem orbitCount_exact_ten (hp : IsPartition 10 parts) :
    orbitCount parts * stabilizerOrder parts = (2 ^ 10 * factorial 10) ^ 2 := by
  rw [orbitCount, hp.1]
  exact Nat.div_mul_cancel (stabilizerOrder_dvd_ten hp)

theorem orbitCount_sum_ten :
    ((partitions 10).map orbitCount).sum = factorial 20 := by decide +kernel

theorem order_values_ten :
    boundaryOrder 10 = 3715891200 ∧ factorial 20 = 2432902008176640000 := by decide +kernel

/-! ## Regression checks -/

theorem partition_examples :
    partitions 4 = [[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]] ∧
      [4, 0] ∉ partitions 4 ∧ [1, 3] ∉ partitions 4 := by decide +kernel

/-- Two odd parts still fail the test, and the repeated size contributes a factor of 2!. -/
theorem repeated_size_example :
    survives [5, 5] = false ∧ stabilizerOrder [5, 5] = 200 := by decide +kernel

end Canon.Partitions
