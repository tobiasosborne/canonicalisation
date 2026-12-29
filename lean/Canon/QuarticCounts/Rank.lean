import Canon.QuarticCounts.Series

/-!
# The trace of an averaging projection

Write an idempotent rational matrix as a sum of products of a column and a
row, with as few summands as possible. The rows are then dual to the columns.
Hence the trace is the number of summands, and the columns are a basis of the
image. For the average of a finite group of matrices the image is the space
of invariant vectors.
-/

namespace Canon.QuarticCounts

open CycleSymmetry (Bij)

variable {α β X : Type}

/-! ## Rational sums over finite types -/

noncomputable def ratTotal [h : Listed α] (f : α → Rat) : Rat :=
  ((Classical.choose h.exists_list).map f).sum

theorem ratTotal_list [h : Listed α] {l : List α} (nodup : l.Nodup) (mem : ∀ x, x ∈ l)
    (f : α → Rat) : ratTotal f = (l.map f).sum := by
  have spec := Classical.choose_spec h.exists_list
  exact sum_perm (((List.perm_ext_iff_of_nodup spec.1 nodup).mpr
    fun x => iff_of_true (spec.2 x) (mem x)).map f)

theorem ratTotal_congr [Listed α] {f g : α → Rat} (h : ∀ x, f x = g x) : ratTotal f = ratTotal g :=
  congrArg ratTotal (funext h)

theorem ratTotal_add [Listed α] (f g : α → Rat) :
    ratTotal (fun x => f x + g x) = ratTotal f + ratTotal g := sum_add _ f g

theorem ratTotal_mul [Listed α] (a : Rat) (f : α → Rat) :
    ratTotal (fun x => a * f x) = a * ratTotal f := sum_mul _ a f

theorem ratTotal_mul_right [Listed α] (a : Rat) (f : α → Rat) :
    ratTotal (fun x => f x * a) = ratTotal f * a := by
  rw [Rat.mul_comm, ← ratTotal_mul]
  exact ratTotal_congr fun _ => Rat.mul_comm ..

theorem ratTotal_comm [Listed α] [Listed β] (f : α → β → Rat) :
    (ratTotal fun a => ratTotal fun b => f a b) = ratTotal fun b => ratTotal fun a => f a b :=
  sum_comm _ _ f

theorem ratTotal_cast [Listed α] (f : α → Int) :
    ((total f : Int) : Rat) = ratTotal fun x => (f x : Rat) := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  rw [total_list nodup mem, ratTotal_list nodup mem]
  clear nodup mem
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Rat.intCast_add, ih]

theorem ratTotal_bij [Listed α] [Listed β] (e : Bij α β) (f : β → Rat) :
    ratTotal (fun x => f (e x)) = ratTotal f := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  rw [ratTotal_list nodup mem, ratTotal_list (nodup.map e fun _ _ ne h => ne (e.inj h))
    fun y => List.mem_map.mpr ⟨e.inv y, mem _, e.right y⟩, List.map_map]
  rfl

theorem ratTotal_option [Listed α] (f : Option α → Rat) :
    ratTotal f = f none + ratTotal fun a => f (some a) := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  rw [ratTotal_list nodup mem, ratTotal_list (l := none :: l.map some)
    (List.nodup_cons.mpr ⟨by simp, nodup.map _ fun _ _ ne h => ne (Option.some.inj h)⟩)
    (fun x => by cases x <;> simp [mem]), List.map_cons, List.map_map]
  rfl

theorem ratTotal_zero [Listed α] : ratTotal (fun _ : α => 0) = 0 := sum_zero _

/-- Pairing with a unit vector picks out one value. -/
theorem ratTotal_unit [Listed α] [DecidableEq α] (a : α) (f : α → Rat) :
    (ratTotal fun x => (if x = a then 1 else 0) * f x) = f a := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  rw [ratTotal_list nodup mem]
  have : (l.map fun x => (if x = a then 1 else 0) * f x).sum = if a ∈ l then f a else 0 := by
    clear mem
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.nodup_cons] at nodup
      rw [List.map_cons, List.sum_cons, ih nodup.2]
      by_cases e : x = a
      · subst e
        simp [nodup.1, Rat.add_zero, Rat.one_mul]
      · simp [e, Ne.symm e, Rat.zero_mul, Rat.zero_add]
  rw [this, ite_eq_left (mem a)]

/-! ## Matrices as sums of products -/

/-- The matrix with entries `P x y` is a sum of `k` products. -/
private def Factored (P : X → X → Rat) (k : Nat) (b c : Fin k → X → Rat) : Prop :=
  ∀ x y, P x y = ratTotal fun i => b i x * c i y

/-- Only the zero combination of the vectors vanishes. -/
private def Independent {k : Nat} (b : Fin k → X → Rat) : Prop :=
  ∀ a : Fin k → Rat, (∀ x, (ratTotal fun i => a i * b i x) = 0) → ∀ i, a i = 0

/-- Single out one index. -/
private theorem isolate {k : Nat} (m : Fin (k + 1)) :
    ∃ e : Bij (Option (Fin k)) (Fin (k + 1)), e none = m := by
  let swap (x : Fin (k + 1)) : Fin (k + 1) := if x = 0 then m else if x = m then 0 else x
  have twice (x : Fin (k + 1)) : swap (swap x) = x := by grind
  refine ⟨Bij.trans ⟨fun v => v.elim 0 Fin.succ, Fin.cases none some,
    fun v => by cases v <;> rfl, Fin.cases rfl fun _ => rfl⟩ ⟨swap, swap, twice, twice⟩, ?_⟩
  show swap 0 = m
  simp [swap]

/-- A dependent family of columns can be shortened. -/
private theorem shorten {P : X → X → Rat} {k : Nat} {b c : Fin (k + 1) → X → Rat}
    (h : Factored P (k + 1) b c) {a : Fin (k + 1) → Rat}
    (zero : ∀ x, (ratTotal fun i => a i * b i x) = 0) {m : Fin (k + 1)} (hm : a m ≠ 0) :
    ∃ b' c' : Fin k → X → Rat, Factored P k b' c' := by
  obtain ⟨e, he⟩ := isolate m
  refine ⟨fun i => b (e (some i)),
    fun i y => c (e (some i)) y - a (e (some i)) / a m * c m y, fun x y => ?_⟩
  have hz := zero x
  rw [← ratTotal_bij e, ratTotal_option, he] at hz
  rw [h x y, ← ratTotal_bij e, ratTotal_option, he]
  have split : (ratTotal fun i : Fin k => b (e (some i)) x *
      (c (e (some i)) y - a (e (some i)) / a m * c m y)) =
      (ratTotal fun i : Fin k => b (e (some i)) x * c (e (some i)) y) +
        -(c m y / a m) * ratTotal fun i : Fin k => a (e (some i)) * b (e (some i)) x := by
    rw [← ratTotal_mul, ← ratTotal_add]
    exact ratTotal_congr fun i => by grind
  rw [split]
  grind

private theorem Factored.flip {P : X → X → Rat} {k : Nat} {b c : Fin k → X → Rat}
    (h : Factored P k b c) : Factored (fun x y => P y x) k c b := fun x y => by
  refine (h y x).trans ?_
  exact ratTotal_congr fun _ => Rat.mul_comm ..

private theorem least_index {Q : Nat → Prop} : ∀ n, Q n → ∃ k, Q k ∧ ∀ m, m < k → ¬ Q m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases k : ∃ m, m < n ∧ Q m
    · obtain ⟨m, lt, hm⟩ := k
      exact ih m lt hm
    · exact ⟨n, h, fun m lt hm => k ⟨m, lt, hm⟩⟩

/-- Every matrix has a factorisation with independent columns and rows. -/
private theorem exists_factorisation [Listed X] (P : X → X → Rat) :
    ∃ (k : Nat) (b c : Fin k → X → Rat), Factored P k b c ∧ Independent b ∧ Independent c := by
  classical
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, CycleSymmetry.Size X n := by
    obtain ⟨l, nodup, mem⟩ := id ‹Listed X›
    refine ⟨l.length, card_size.mp ?_⟩
    rw [card, total_list nodup mem]
    clear nodup mem
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  have start : ∃ b c : Fin n → X → Rat, Factored P n b c :=
    ⟨fun i x => if e.inv i = x then 1 else 0, fun i => P (e.inv i), fun x y => by
      rw [← ratTotal_bij e]
      simp only [e.left]
      exact (ratTotal_unit x fun z => P z y).symm⟩
  obtain ⟨k, ⟨b, c, h⟩, least⟩ :=
    least_index (Q := fun k => ∃ b c : Fin k → X → Rat, Factored P k b c) n start
  refine ⟨k, b, c, h, fun a zero i => ?_, fun a zero i => ?_⟩
  · match k with
    | 0 => exact nomatch i
    | k + 1 =>
      refine Classical.byContradiction fun ne => least k (Nat.lt_succ_self k) ?_
      exact shorten h zero ne
  · match k with
    | 0 => exact nomatch i
    | k + 1 =>
      refine Classical.byContradiction fun ne => least k (Nat.lt_succ_self k) ?_
      obtain ⟨b', c', h'⟩ := shorten h.flip zero ne
      exact ⟨c', b', h'.flip⟩

/-- A subspace of rational functions with an explicit basis of `k` members.
Every member of the space has exactly one list of coordinates. -/
def HasDimension (S : (X → Rat) → Prop) (k : Nat) : Prop :=
  ∃ b : Fin k → X → Rat, (∀ i, S (b i)) ∧ ∀ v, S v →
    ∃ a : Fin k → Rat, (∀ x, v x = ratTotal fun i => a i * b i x) ∧
      ∀ a' : Fin k → Rat, (∀ x, v x = ratTotal fun i => a' i * b i x) → a' = a

/-- The image of an idempotent matrix has dimension equal to its trace. -/
theorem idempotent_dimension [Listed X] (P : X → X → Rat)
    (idem : ∀ x y, (ratTotal fun z => P x z * P z y) = P x y) :
    ∃ k : Nat, (ratTotal fun x => P x x) = k ∧
      HasDimension (fun v => ∀ x, (ratTotal fun y => P x y * v y) = v x) k := by
  classical
  obtain ⟨k, b, c, h, hb, hc⟩ := exists_factorisation P
  let M (i j : Fin k) : Rat := ratTotal fun z => c i z * b j z
  have dual (i j : Fin k) : M i j = if j = i then 1 else 0 := by
    -- Expand `P * P - P` first in the columns and then in the rows.
    have rows (i : Fin k) (y : X) : (ratTotal fun j => M i j * c j y) - c i y = 0 := by
      refine hb (fun i => (ratTotal fun j => M i j * c j y) - c i y) (fun x => ?_) i
      have e : (ratTotal fun i => ((ratTotal fun j => M i j * c j y) - c i y) * b i x) =
          (ratTotal fun z => P x z * P z y) - P x y := by
        have right : (ratTotal fun z => P x z * P z y) =
            ratTotal fun i => b i x * ratTotal fun j => M i j * c j y := by
          calc (ratTotal fun z => P x z * P z y)
              = ratTotal fun z => ratTotal fun i => ratTotal fun j =>
                  b i x * (c i z * b j z * c j y) := ratTotal_congr fun z => by
                rw [h x z, h z y, ← ratTotal_mul_right]
                refine ratTotal_congr fun i => ?_
                rw [← ratTotal_mul]
                exact ratTotal_congr fun j => by grind
            _ = ratTotal fun i => b i x * ratTotal fun j => M i j * c j y := by
                rw [ratTotal_comm]
                refine ratTotal_congr fun i => ?_
                rw [ratTotal_comm, ← ratTotal_mul]
                refine ratTotal_congr fun j => ?_
                rw [ratTotal_mul, ratTotal_mul_right]
        rw [right, h x y, show ∀ u v : Rat, u - v = u + -1 * v by grind, ← ratTotal_mul,
          ← ratTotal_add]
        exact ratTotal_congr fun i => by grind
      rw [e, idem]
      grind
    have := hc (fun j => M i j - if j = i then 1 else 0) (fun y => ?_) j
    · grind
    · have e : (ratTotal fun j => (M i j - if j = i then 1 else 0) * c j y) =
          (ratTotal fun j => M i j * c j y) + -1 * ratTotal fun j =>
            (if j = i then 1 else 0) * c j y := by
        rw [← ratTotal_mul, ← ratTotal_add]
        exact ratTotal_congr fun j => by grind
      rw [e, ratTotal_unit]
      have := rows i y
      grind
  have coordinates (a : Fin k → Rat) (i : Fin k) :
      (ratTotal fun z => c i z * ratTotal fun j => a j * b j z) = a i := by
    calc (ratTotal fun z => c i z * ratTotal fun j => a j * b j z)
        = ratTotal fun j => M i j * a j := by
          simp only [← ratTotal_mul]
          rw [ratTotal_comm]
          refine ratTotal_congr fun j => ?_
          rw [← ratTotal_mul_right]
          exact ratTotal_congr fun z => by grind
      _ = a i := by simp only [dual]; exact ratTotal_unit i a
  have act (v : X → Rat) (x : X) : (ratTotal fun y => P x y * v y) =
      ratTotal fun i => (ratTotal fun y => c i y * v y) * b i x := by
    calc (ratTotal fun y => P x y * v y)
        = ratTotal fun y => ratTotal fun i => b i x * (c i y * v y) := ratTotal_congr fun y => by
          rw [h x y, ← ratTotal_mul_right]
          exact ratTotal_congr fun i => by grind
      _ = _ := by
          rw [ratTotal_comm]
          refine ratTotal_congr fun i => ?_
          rw [ratTotal_mul, Rat.mul_comm]
  refine ⟨k, ?_, b, fun i x => ?_, fun v hv => ?_⟩
  · calc (ratTotal fun x => P x x) = ratTotal fun i : Fin k => M i i := by
          rw [ratTotal_congr fun x => h x x]
          rw [ratTotal_comm]
          exact ratTotal_congr fun i => ratTotal_congr fun x => Rat.mul_comm ..
      _ = ratTotal fun _ : Fin k => ((1 : Int) : Rat) :=
          ratTotal_congr fun i => by rw [dual, ite_eq_left rfl]; rfl
      _ = k := by
          rw [← ratTotal_cast]
          exact congrArg (Int.cast (R := Rat)) (card_fin k)
  · rw [act]
    have (j : Fin k) : (ratTotal fun y => c j y * b i y) = if i = j then 1 else 0 := dual j i
    simp only [this]
    rw [ratTotal_congr fun j => by
      rw [show (if i = j then (1 : Rat) else 0) = if j = i then 1 else 0 by grind]]
    exact ratTotal_unit i fun j => b j x
  · refine ⟨fun i => ratTotal fun y => c i y * v y, fun x => ?_, fun a ha => funext fun i => ?_⟩
    · rw [← act, hv]
    · rw [← coordinates a i]
      exact ratTotal_congr fun z => by rw [ha]

end Canon.QuarticCounts
