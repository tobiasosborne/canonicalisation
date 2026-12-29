import Canon.QuarticCounts.Wreath

/-!
# The recurrence in the number of vertices

`groupSum K n c` depends only on the character values recorded in `K` and on
the matching counts of `Matchings`. `weighted_vertices` identifies it with the
sum over all vertex and slot permutations.
-/

namespace Canon.QuarticCounts

open CycleSymmetry (Bij)

/-! ## Cycle types of the slot permutations -/

/-- The cycle type of a slot permutation, from its fixed points and the
square of its action on slot zero. -/
def slotType (p : Slots) : List Nat :=
  if p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2 then [1, 1, 1, 1]
  else if ∃ x, p x = x then if ∀ x, p (p x) = x then [1, 1, 2] else [1, 3]
  else if p (p 0) = 0 then [2, 2] else [4]

/-- Four values as a function on the slots. -/
private def quad (a b c d : Fin 4) (x : Fin 4) : Fin 4 :=
  if x = 0 then a else if x = 1 then b else if x = 2 then c else d

private theorem quad_eta (f : Fin 4 → Fin 4) : quad (f 0) (f 1) (f 2) (f 3) = f := by
  funext x
  match x with
  | 0 | 1 | 2 | 3 => rfl

/-- A standard permutation of each cycle type. -/
private def standard (c : List Nat) : Fin 4 → Fin 4 :=
  if c = [1, 1, 1, 1] then quad 0 1 2 3
  else if c = [1, 1, 2] then quad 0 1 3 2
  else if c = [1, 3] then quad 0 2 3 1
  else if c = [2, 2] then quad 1 0 3 2
  else quad 1 2 3 0

private def typeOf (f : Fin 4 → Fin 4) : List Nat :=
  if f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 then [1, 1, 1, 1]
  else if ∃ x, f x = x then if ∀ x, f (f x) = x then [1, 1, 2] else [1, 3]
  else if f (f 0) = 0 then [2, 2] else [4]

private theorem standard_search : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    ∃ a' b' c' d' : Fin 4, [a', b', c', d'].Nodup ∧
      ∀ x, quad a' b' c' d' (quad a b c d x) =
        standard (typeOf (quad a b c d)) (quad a' b' c' d' x) := by
  decide +kernel

private theorem quad_bij : ∀ a b c d : Fin 4, [a, b, c, d].Nodup →
    ∃ a' b' c' d' : Fin 4, (∀ x, quad a' b' c' d' (quad a b c d x) = x) ∧
      ∀ x, quad a b c d (quad a' b' c' d' x) = x := by
  decide +kernel

private theorem standard_slots (p : Slots) :
    Nonempty (Conjugacy p.toFun (standard (slotType p))) := by
  have distinct : [p 0, p 1, p 2, p 3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, by simp⟩ <;> exact fun e => absurd (p.inj e) (by decide)
  obtain ⟨a, b, c, d, dis, eq⟩ := standard_search _ _ _ _ distinct
  obtain ⟨a', b', c', d', left, right⟩ := quad_bij a b c d dis
  have eta : quad (p 0) (p 1) (p 2) (p 3) = p.toFun := quad_eta p.toFun
  rw [eta] at eq
  exact ⟨⟨⟨quad a b c d, quad a' b' c' d', left, right⟩, eq⟩⟩

private theorem slotType_mem (p : Slots) :
    slotType p ∈ [[1, 1, 1, 1], [1, 1, 2], [1, 3], [2, 2], [4]] := by
  unfold slotType
  split
  · simp
  · split
    · split <;> simp
    · split <;> simp

/-- The position of a point when the cycles are laid end to end. -/
private def number : (c : List Nat) → Points c → Nat
  | _ :: _, .inl i => i.val
  | a :: c, .inr x => a + number c x

private instance decEqPoints : ∀ c : List Nat, DecidableEq (Points c)
  | [] => inferInstanceAs (DecidableEq Empty)
  | a :: c =>
    have := decEqPoints c
    inferInstanceAs (DecidableEq (Fin a ⊕ Points c))

private instance decAllPoints : ∀ (c : List Nat) (P : Points c → Prop) [DecidablePred P],
    Decidable (∀ x, P x)
  | [], _, _ => isTrue nofun
  | a :: c, P, h =>
    have (i : Fin a) : Decidable (P (.inl i)) := h _
    have : DecidablePred fun x : Points c => P (.inr x) := fun _ => h _
    have := decAllPoints c fun x => P (.inr x)
    decidable_of_iff ((∀ i : Fin a, P (.inl i)) ∧ ∀ x : Points c, P (.inr x))
      ⟨fun h x => match x with | .inl i => h.1 i | .inr x => h.2 x,
        fun h => ⟨fun i => h (.inl i), fun x => h (.inr x)⟩⟩

private theorem standard_points (c : List Nat)
    (h : c ∈ [[1, 1, 1, 1], [1, 1, 2], [1, 3], [2, 2], [4]]) :
    Nonempty (Conjugacy (standard c) (rot c)) := by
  have build (c : List Nat) (f : Fin 4 → Points c)
      (left : ∀ x, Fin.ofNat 4 (number c (f x)) = x) (right : ∀ y, f (Fin.ofNat 4 (number c y)) = y)
      (eq : ∀ x, f (standard c x) = rot c (f x)) : Nonempty (Conjugacy (standard c) (rot c)) :=
    ⟨⟨⟨f, fun y => Fin.ofNat 4 (number c y), left, right⟩, eq⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact build _ (fun | 0 => .inl 0 | 1 => .inr (.inl 0) | 2 => .inr (.inr (.inl 0))
                       | 3 => .inr (.inr (.inr (.inl 0)))) (by decide) (by decide) (by decide)
  · exact build _ (fun | 0 => .inl 0 | 1 => .inr (.inl 0) | 2 => .inr (.inr (.inl 0))
                       | 3 => .inr (.inr (.inl 1))) (by decide) (by decide) (by decide)
  · exact build _ (fun | 0 => .inl 0 | 1 => .inr (.inl 0) | 2 => .inr (.inl 1)
                       | 3 => .inr (.inl 2)) (by decide) (by decide) (by decide)
  · exact build _ (fun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr (.inl 0)
                       | 3 => .inr (.inl 1)) (by decide) (by decide) (by decide)
  · exact build _ (fun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3)
      (by decide) (by decide) (by decide)

/-! ## Stretched cycles -/

variable {X Y : Type}

private def Conjugacy.around {g : X → X} {h : Y → Y} (e : Conjugacy g h) (k : Nat) :
    Conjugacy (around k g) (around k h) where
  bij := ⟨fun x => (x.1, e.bij x.2), fun x => (x.1, e.bij.inv x.2),
    fun _ => Prod.ext rfl (e.bij.left _), fun _ => Prod.ext rfl (e.bij.right _)⟩
  eq x := by
    by_cases h : x.1.val < k <;> simp [QuarticCounts.around, h, e.eq]

private def aroundSum (g : X → X) (h : Y → Y) (k : Nat) :
    Conjugacy (around k (Sum.map g h)) (Sum.map (around k g) (around k h)) where
  bij := ⟨fun x => x.2.elim (fun y => .inl (x.1, y)) fun y => .inr (x.1, y),
    Sum.elim (fun x => (x.1, .inl x.2)) fun x => (x.1, .inr x.2),
    fun ⟨_, x⟩ => by cases x <;> rfl, fun x => by cases x <;> rfl⟩
  eq x := by
    obtain ⟨i, x⟩ := x
    by_cases h : i.val < k <;> cases x <;> simp [around, h]

private def aroundTurn (a k : Nat) :
    Conjugacy (around k (turn (a := a) 1)) (turn (a := (k + 1) * a) 1) where
  bij := ⟨fun x => ⟨x.1.val + (k + 1) * x.2.val, by
      have := x.1.property
      calc x.1.val + (k + 1) * x.2.val < (k + 1) + (k + 1) * x.2.val := by omega
        _ = (k + 1) * (x.2.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ (k + 1) * a := Nat.mul_le_mul_left _ x.2.isLt⟩,
    fun y => (⟨y.val % (k + 1), Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))⟩,
      ⟨y.val / (k + 1), Nat.div_lt_of_lt_mul y.isLt⟩),
    fun x => by
      have := x.1.property
      refine Prod.ext (Subtype.ext ?_) (Fin.ext ?_)
      · show (x.1.val + (k + 1) * x.2.val) % (k + 1) = _
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · show (x.1.val + (k + 1) * x.2.val) / (k + 1) = _
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add],
    fun y => Fin.ext (Nat.mod_add_div ..)⟩
  eq x := by
    obtain ⟨⟨i, hi⟩, x⟩ := x
    refine Fin.ext ?_
    by_cases h : i < k
    · simp only [around, h, dite_true, turn]
      rw [Nat.mod_eq_of_lt]
      · omega
      · calc i + (k + 1) * x.val + 1 < (k + 1) + (k + 1) * x.val := by omega
          _ = (k + 1) * (x.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
          _ ≤ (k + 1) * a := Nat.mul_le_mul_left _ x.isLt
    · obtain rfl : i = k := by omega
      simp only [around, Nat.lt_irrefl, dite_false, turn, Nat.zero_add]
      rw [← Nat.mul_mod_mul_left, Nat.mul_add]
      congr 1
      omega

private def aroundPoints (k : Nat) :
    ∀ c : List Nat, Conjugacy (around k (rot c)) (rot (c.map ((k + 1) * ·)))
  | [] =>
    { bij := ⟨fun x => (x.2 : Empty).elim, fun x => (x : Empty).elim,
        fun x => (x.2 : Empty).elim, fun x => (x : Empty).elim⟩
      eq := fun x => (x.2 : Empty).elim }
  | a :: c => (aroundSum (turn (a := a) 1) (rot c) k).trans ((aroundTurn a k).sum (aroundPoints k c))

theorem slotType_cycles : Cycles slotType := fun r k => by
  obtain ⟨e⟩ := standard_slots r
  obtain ⟨f⟩ := standard_points _ (slotType_mem r)
  exact ⟨((e.trans f).around k).trans (aroundPoints k _)⟩

/-! ## The number of vertices -/

/-- Values of a class function, as integer weights attached to cycle types. -/
abbrev Kind := List (Int × List Nat)

/-- Pair the weights with a function of the cycle type. -/
def Kind.sum (K : Kind) (f : List Nat → Int) : Int := (K.map fun t => t.1 * f t.2).sum

variable {D : Type} [Listed D]

/-- The weights in `K` add up the character over each cycle type. -/
def Records (K : Kind) (R : Representation D) : Prop :=
  ∀ f : List Nat → Int, (total fun p : Slots => R.character p * f (slotType p)) = K.sum f

/-- The sum of trace times fixed matchings over all permutations of `n`
vertices and their slots, with extra cycles `c`. -/
noncomputable def groupSum (R : Representation D) (n : Nat) (c : List Nat) : Int :=
  weighted R (fun _ : Fin n => 0) c

/-- One vertex stands for a path of `k + 1` and `n` others stand for themselves. -/
private def path (k n : Nat) (v : Option (Fin n)) : Nat := v.elim k fun _ => 0

private noncomputable def pathSum (R : Representation D) (k n : Nat) (c : List Nat) : Int :=
  weighted R (path k n) c

theorem groupSum_zero (R : Representation D) (c : List Nat) : groupSum R 0 c = count c := by
  let g : Wreath (Fin 0) := (Bij.refl _, nofun)
  have only (x : Wreath (Fin 0)) : x = g := Prod.ext (Bij.ext nofun) (funext nofun)
  rw [groupSum, weighted, total_single g _ fun x ne => absurd (only x) ne]
  have trace : R.trace g = 1 := by
    rw [Representation.trace, total_single (fun v : Fin 0 => nomatch v) _
      fun x ne => absurd (funext nofun) ne, product_list (l := []) .nil nofun]
    rfl
  rw [trace, Int.one_mul, count]
  refine Conjugacy.card_fixed ⟨⟨Sum.elim (fun x => nomatch x.vertex) id, Sum.inr, fun x => ?_,
    fun _ => rfl⟩, fun x => ?_⟩
  · cases x with
    | inl x => exact nomatch x.vertex
    | inr => rfl
  · cases x with
    | inl x => exact nomatch x.vertex
    | inr => rfl

private def firstVertex (n : Nat) : Bij (Fin (n + 1)) (Option (Fin n)) where
  toFun := Fin.cases none some
  inv v := v.elim 0 Fin.succ
  left := Fin.cases rfl fun _ => rfl
  right v := by cases v <;> rfl

private theorem groupSum_succ (R : Representation D) (n : Nat) (c : List Nat) :
    groupSum R (n + 1) c = pathSum R 0 n c := by
  rw [groupSum, pathSum, ← weighted_relabel R (firstVertex n)]
  congr 1
  funext v
  exact Fin.cases rfl (fun _ => rfl) v

private theorem card_slots : card Slots = 24 := card_size.mpr (CycleSymmetry.permutation_order 4)

/-- Close the long path at once, or let it absorb another vertex. -/
private theorem pathSum_step {K : Kind} {R : Representation D} (h : Records K R) (k n : Nat)
    (c : List Nat) : pathSum R k n c =
      (K.sum fun t => groupSum R n (t.map ((k + 1) * ·) ++ c)) +
        24 * (n * if n = 0 then 0 else pathSum R (k + 1) (n - 1) c) := by
  rw [pathSum, weighted_option R slotType_cycles, card_slots]
  congr 1
  · exact h fun t => groupSum R n (t.map ((k + 1) * ·) ++ c)
  · congr 1
    match n with
    | 0 => rw [total_list (l := []) .nil nofun]; simp
    | n + 1 =>
      have (b : Fin (n + 1)) : weighted R (mergedPath (path k (n + 1)) b) c =
          pathSum R (k + 1) n c := by
        -- Exchange `b` with the first vertex.
        let swap (x : Fin (n + 1)) : Fin (n + 1) := if x = b then 0 else if x = 0 then b else x
        have twice (x : Fin (n + 1)) : swap (swap x) = x := by grind
        let e : Bij (Fin (n + 1)) (Option (Fin n)) := Bij.trans ⟨swap, swap, twice, twice⟩ (firstVertex n)
        rw [pathSum, ← weighted_relabel R e]
        congr 1
        funext v
        by_cases hv : v = b
        · subst hv
          have : e v = none := by
            show firstVertex n (swap v) = none
            simp only [swap, ite_true]
            rfl
          simp only [this, mergedPath, ite_true]
          show 0 + k + 1 = k + 1
          omega
        · have : e v ≠ none := fun z => hv (e.inj (z.trans (by
            show none = firstVertex n (swap b)
            simp only [swap, ite_true]
            rfl)))
          obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp this
          simp only [hw, mergedPath, hv, ite_false]
          rfl
      rw [total_congr this, total_const, card_fin, Int.mul_comm]
      simp

/-- The group sum divided by the order of the group. -/
noncomputable def average (R : Representation D) (n : Nat) (c : List Nat) : Rat :=
  groupSum R n c / (24 ^ n * CycleSymmetry.factorial n : Nat)

private noncomputable def pathAverage (R : Representation D) (k n : Nat) (c : List Nat) : Rat :=
  pathSum R k n c / (24 * (24 ^ n * CycleSymmetry.factorial n : Nat))

private theorem factorial_pos : ∀ n, 0 < CycleSymmetry.factorial n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factorial_pos n)

private theorem order_ne (n : Nat) : ((24 ^ n * CycleSymmetry.factorial n : Nat) : Rat) ≠ 0 := by
  have := Nat.mul_pos (Nat.pow_pos (n := n) (show 0 < 24 by decide)) (factorial_pos n)
  exact_mod_cast Nat.ne_of_gt this

private theorem order_succ (n : Nat) :
    ((24 ^ (n + 1) * CycleSymmetry.factorial (n + 1) : Nat) : Rat) =
      24 * (n + 1 : Nat) * (24 ^ n * CycleSymmetry.factorial n : Nat) := by
  rw [show 24 ^ (n + 1) * CycleSymmetry.factorial (n + 1) =
    24 * (n + 1) * (24 ^ n * CycleSymmetry.factorial n) by
      rw [CycleSymmetry.factorial, Nat.pow_succ]; ac_rfl]
  simp only [Rat.natCast_mul]
  rfl

/-- The contribution to the average from closing a path of `k + 1` vertices. -/
noncomputable def closing (K : Kind) (R : Representation D) (n : Nat) (c : List Nat) (k : Nat) :
    Rat :=
  (K.map fun t => (t.1 : Rat) / 24 * average R n (t.2.map ((k + 1) * ·) ++ c)).sum

private theorem closing_eq (K : Kind) (R : Representation D) (n : Nat) (c : List Nat) (k : Nat) :
    (K.sum (fun t => groupSum R n (t.map ((k + 1) * ·) ++ c)) : Rat) /
      (24 * (24 ^ n * CycleSymmetry.factorial n : Nat)) = closing K R n c k := by
  have := order_ne n
  unfold closing average Kind.sum
  generalize ((24 ^ n * CycleSymmetry.factorial n : Nat) : Rat) = d at this
  induction K with
  | nil => simp [Rat.div_def]
  | cons t K ih =>
    simp only [List.map_cons, List.sum_cons, Rat.intCast_add, Rat.intCast_mul, ← ih]
    grind

private theorem pathAverage_step {K : Kind} {R : Representation D} (h : Records K R) (k n : Nat)
    (c : List Nat) : pathAverage R k n c =
      closing K R n c k + if n = 0 then 0 else pathAverage R (k + 1) (n - 1) c := by
  rw [pathAverage, pathSum_step h, ← closing_eq]
  match n with
  | 0 => simp [Rat.add_zero]
  | n + 1 =>
    have := order_ne n
    have : ((n + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, pathAverage, order_succ,
      Rat.intCast_add, Rat.intCast_mul]
    rw [show (((n + 1 : Nat) : Int) : Rat) = ((n + 1 : Nat) : Rat) from rfl]
    grind

private theorem pathAverage_sum {K : Kind} {R : Representation D} (h : Records K R) (n : Nat) :
    ∀ (k : Nat) (c : List Nat), pathAverage R k n c =
      ((List.range (n + 1)).map fun i => closing K R (n - i) c (k + i)).sum := by
  induction n with
  | zero =>
    intro k c
    rw [pathAverage_step h]
    simp
  | succ n ih =>
    intro k c
    rw [pathAverage_step h, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
      ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel, ih]
    congr 3
    funext i
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_sub_add_right]
    congr 1
    omega

/-- **The logarithmic derivative.** Every average is a sum of earlier ones. -/
theorem average_step {K : Kind} {R : Representation D} (h : Records K R) (n : Nat) (c : List Nat) :
    (n : Rat) * average R n c = ((List.range n).map fun k => closing K R (n - 1 - k) c k).sum := by
  match n with
  | 0 => simp
  | n + 1 =>
    have := order_ne n
    have : ((n + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e : ((n + 1 : Nat) : Rat) * average R (n + 1) c = pathAverage R 0 n c := by
      rw [average, pathAverage, groupSum_succ, order_succ]
      grind
    rw [e, pathAverage_sum h]
    simp only [Nat.zero_add, Nat.add_sub_cancel]

theorem average_zero (R : Representation D) (c : List Nat) : average R 0 c = count c := by
  rw [average, groupSum_zero]
  show (count c : Rat) / ((1 : Nat) : Rat) = _
  grind

end Canon.QuarticCounts
