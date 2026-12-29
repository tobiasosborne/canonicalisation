import Canon.CycleSymmetry

/-!
# Sums over finite types

A type is listed when some duplicate-free list contains every member. The
value of `total` does not depend on the list. This gives reindexing along
bijections, exchange of sums and grouping by the value of a function.
-/

namespace Canon.QuarticCounts

open CycleSymmetry (Bij Size)

variable {α β γ : Type}

/-- Some duplicate-free list contains every member of the type. -/
class Listed (α : Type) : Prop where
  exists_list : ∃ l : List α, l.Nodup ∧ ∀ x, x ∈ l

/-- The sum of the values of a function on a finite type. -/
noncomputable def total [h : Listed α] (f : α → Int) : Int :=
  ((Classical.choose h.exists_list).map f).sum

/-- The number of members of a finite type. -/
noncomputable def card (α : Type) [Listed α] : Int := total fun _ : α => 1

/-! ## Lists -/

private theorem perm_sum {xs ys : List Int} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

private theorem sum_append (xs ys : List Int) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; omega

/-- Any complete list without duplicates computes the sum. -/
theorem total_list [h : Listed α] {l : List α} (nodup : l.Nodup) (mem : ∀ x, x ∈ l)
    (f : α → Int) : total f = (l.map f).sum := by
  have spec := Classical.choose_spec h.exists_list
  exact perm_sum (((List.perm_ext_iff_of_nodup spec.1 nodup).mpr
    fun x => iff_of_true (spec.2 x) (mem x)).map f)

theorem total_congr [Listed α] {f g : α → Int} (h : ∀ x, f x = g x) : total f = total g :=
  congrArg total (funext h)

private theorem list_add (l : List α) (f g : α → Int) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem list_mul (l : List α) (c : Int) (f : α → Int) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem total_add [Listed α] (f g : α → Int) :
    total (fun x => f x + g x) = total f + total g := list_add _ f g

theorem total_mul [Listed α] (c : Int) (f : α → Int) :
    total (fun x => c * f x) = c * total f := list_mul _ c f

theorem total_mul_right [Listed α] (c : Int) (f : α → Int) :
    total (fun x => f x * c) = total f * c := by
  rw [Int.mul_comm, ← total_mul]
  exact total_congr fun x => Int.mul_comm ..

theorem total_const [Listed α] (c : Int) : total (fun _ : α => c) = c * card α := by
  rw [card, ← total_mul]
  simp

theorem total_zero [Listed α] : total (fun _ : α => 0) = 0 := by
  rw [total_const, Int.zero_mul]

/-! ## Products -/

/-- The product of the values of a function on a finite type. -/
noncomputable def product [h : Listed α] (f : α → Int) : Int :=
  ((Classical.choose h.exists_list).map f).foldr (· * ·) 1

private theorem perm_product {xs ys : List Int} (p : xs.Perm ys) :
    xs.foldr (· * ·) 1 = ys.foldr (· * ·) 1 := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.foldr_cons, Int.mul_left_comm]
  | trans _ _ a b => exact a.trans b

theorem product_list [h : Listed α] {l : List α} (nodup : l.Nodup) (mem : ∀ x, x ∈ l)
    (f : α → Int) : product f = (l.map f).foldr (· * ·) 1 := by
  have spec := Classical.choose_spec h.exists_list
  exact perm_product (((List.perm_ext_iff_of_nodup spec.1 nodup).mpr
    fun x => iff_of_true (spec.2 x) (mem x)).map f)

theorem product_congr [Listed α] {f g : α → Int} (h : ∀ x, f x = g x) : product f = product g :=
  congrArg product (funext h)

/-- Absorb a sum over one factor of a product. -/
theorem total_product [Listed α] [Listed β] (a : α) (weight : β → Int) (f : β → α → Int)
    (g : α → Int) (off : ∀ y x, x ≠ a → f y x = g x)
    (at_a : (total fun y => weight y * f y a) = g a) :
    (total fun y => weight y * product (f y)) = product g := by
  classical
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  have split : ∀ (l : List α), l.Nodup → ∀ h : α → Int, a ∈ l →
      (l.map h).foldr (· * ·) 1 = h a * ((l.filter (· ≠ a)).map h).foldr (· * ·) 1 := by
    intro l nodup h mem
    induction l with
    | nil => cases mem
    | cons x l ih =>
      rw [List.nodup_cons] at nodup
      by_cases e : x = a
      · subst e
        have : l.filter (· ≠ x) = l := List.filter_eq_self.mpr fun y hy => by
          simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
          exact fun e => nodup.1 (e ▸ hy)
        simp only [List.map_cons, List.foldr_cons]
        rw [List.filter_cons_of_neg (by simp), this]
      · rw [List.filter_cons_of_pos (by simpa using e)]
        simp only [List.map_cons, List.foldr_cons]
        rw [ih nodup.2 ((List.mem_cons.mp mem).resolve_left (Ne.symm e)), Int.mul_left_comm]
  have rest (y : β) : (l.filter (· ≠ a)).map (f y) = (l.filter (· ≠ a)).map g :=
    List.map_congr_left fun x hx => off y x (by simpa using (List.mem_filter.mp hx).2)
  rw [product_list nodup mem, split l nodup g (mem a), ← at_a, ← total_mul_right]
  refine total_congr fun y => ?_
  rw [product_list nodup mem, split l nodup (f y) (mem a), rest, Int.mul_assoc]

/-! ## Finite types -/

/-- A type that embeds in a listed type is listed. -/
theorem Listed.of_injective [h : Listed β] (f : α → β) (inj : ∀ {x y}, f x = f y → x = y) :
    Listed α := by
  classical
  obtain ⟨l, nodup, mem⟩ := h
  refine ⟨l.filterMap fun y => if h : ∃ x, f x = y then some (Classical.choose h) else none, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_filterMap]
    refine nodup.imp fun {a b} ne x hx y hy e => ne ?_
    simp only [Option.dite_none_right_eq_some, Option.some.injEq] at hx hy
    obtain ⟨ha, rfl⟩ := hx
    obtain ⟨hb, rfl⟩ := hy
    rw [← Classical.choose_spec ha, ← Classical.choose_spec hb, e]
  · intro x
    have hx : ∃ y, f y = f x := ⟨x, rfl⟩
    exact List.mem_filterMap.mpr ⟨f x, mem _, by
      rw [dite_eq_left hx, inj (Classical.choose_spec hx)]⟩

theorem Listed.of_bij [Listed β] (e : Bij α β) : Listed α := .of_injective e e.inj

instance (n : Nat) : Listed (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
instance : Listed Empty := ⟨[], .nil, nofun⟩
instance : Listed Unit := ⟨[()], by simp, by simp⟩

instance [h : Listed α] {β : α → Type} [k : ∀ a, Listed (β a)] : Listed (Σ a, β a) := by
  obtain ⟨l, nodup, mem⟩ := h
  refine ⟨l.flatMap fun a => (Classical.choose (k a).exists_list).map (Sigma.mk a), ?_, ?_⟩
  · refine List.pairwise_flatMap.mpr ⟨?_, nodup.imp ?_⟩
    · intro a _
      exact (Classical.choose_spec (k a).exists_list).1.map _ fun x y ne e =>
        ne (eq_of_heq (Sigma.mk.inj e).2)
    · intro a b ne x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst e)
  · intro ⟨a, b⟩
    exact List.mem_flatMap.mpr ⟨a, mem a, List.mem_map.mpr
      ⟨b, (Classical.choose_spec (k a).exists_list).2 b, rfl⟩⟩

/-- Pairs as a dependent sum with constant fibres. -/
def pairs (α β : Type) : Bij (α × β) (Σ _ : α, β) :=
  ⟨fun p => ⟨p.1, p.2⟩, fun p => (p.1, p.2), fun _ => rfl, fun _ => rfl⟩

instance [Listed α] [Listed β] : Listed (α × β) := .of_bij (pairs α β)

/-- A tagged union as a dependent sum over the tag. -/
def tagged (α β : Type) : Bij (α ⊕ β) (Σ b : Bool, cond b α β) where
  toFun
    | .inl a => ⟨true, a⟩
    | .inr b => ⟨false, b⟩
  inv
    | ⟨true, a⟩ => .inl a
    | ⟨false, b⟩ => .inr b
  left x := by cases x <;> rfl
  right x := by obtain ⟨_ | _, _⟩ := x <;> rfl

instance : Listed Bool := ⟨[true, false], by simp, by simp⟩

instance [Listed α] [Listed β] : Listed (α ⊕ β) :=
  have : ∀ b : Bool, Listed (cond b α β) := fun b => by cases b <;> assumption
  .of_bij (tagged α β)

/-- An optional value as a tagged union with a single extra member. -/
def optional (α : Type) : Bij (Option α) (Unit ⊕ α) where
  toFun
    | none => .inl ()
    | some a => .inr a
  inv
    | .inl _ => none
    | .inr a => some a
  left x := by cases x <;> rfl
  right x := by cases x <;> rfl

instance [Listed α] : Listed (Option α) := .of_bij (optional α)

instance [Listed α] (P : α → Prop) : Listed { x // P x } := .of_injective Subtype.val Subtype.ext

instance [Listed α] (r : Setoid α) : Listed (Quotient r) :=
  .of_injective (fun q => Classical.choose q.exists_rep) fun {x y} h => by
    rw [← Classical.choose_spec x.exists_rep, h, Classical.choose_spec y.exists_rep]

private theorem listed_tuples (β : Type) [Listed β] : ∀ n : Nat, Listed (Fin n → β)
  | 0 => ⟨[nofun], by simp, fun f => by simp [funext_iff]⟩
  | n + 1 =>
    have := listed_tuples β n
    .of_injective (β := β × (Fin n → β)) (fun f => (f 0, fun i => f i.succ)) fun {f g} h => by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) i

instance [h : Listed α] [Listed β] : Listed (α → β) := by
  obtain ⟨l, _, mem⟩ := h
  have := listed_tuples β l.length
  refine .of_injective (β := Fin l.length → β) (fun f i => f l[i]) fun {f g} h => funext fun x => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (mem x)
  exact congrFun h ⟨i, hi⟩

instance [Listed α] [Listed β] : Listed (Bij α β) :=
  .of_injective Bij.toFun fun h => Bij.ext (congrFun h)

/-! ## Reindexing and grouping -/

theorem total_bij [Listed α] [Listed β] (e : Bij α β) (f : β → Int) :
    total (fun x => f (e x)) = total f := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  rw [total_list nodup mem, total_list (nodup.map e fun _ _ ne h => ne (e.inj h))
    fun y => List.mem_map.mpr ⟨e.inv y, mem _, e.right y⟩, List.map_map]
  rfl

theorem product_bij [Listed α] [Listed β] (e : Bij α β) (f : β → Int) :
    product (fun x => f (e x)) = product f := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  rw [product_list nodup mem, product_list (nodup.map e fun _ _ ne h => ne (e.inj h))
    fun y => List.mem_map.mpr ⟨e.inv y, mem _, e.right y⟩, List.map_map]
  rfl

theorem product_option [Listed α] (f : Option α → Int) :
    product f = f none * product fun a => f (some a) := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  rw [product_list nodup mem, product_list (l := none :: l.map some)
    (List.nodup_cons.mpr ⟨by simp, nodup.map _ fun _ _ ne h => ne (Option.some.inj h)⟩)
    (fun x => by cases x <;> simp [mem]), List.map_cons, List.map_map]
  rfl

theorem product_empty (f : Empty → Int) : product f = 1 := by
  rw [product_list (l := []) .nil nofun]
  rfl

theorem card_bij [Listed α] [Listed β] (e : Bij α β) : card α = card β := total_bij e fun _ => 1

theorem total_sigma [Listed α] {β : α → Type} [∀ a, Listed (β a)] (f : (Σ a, β a) → Int) :
    total f = total fun a => total fun b => f ⟨a, b⟩ := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  let row (a : α) := (Classical.choose (‹∀ a, Listed (β a)› a).exists_list)
  have spec (a : α) := Classical.choose_spec (‹∀ a, Listed (β a)› a).exists_list
  have all : ∀ x, x ∈ l.flatMap fun a => (row a).map (Sigma.mk a) := fun ⟨a, b⟩ =>
    List.mem_flatMap.mpr ⟨a, mem a, List.mem_map.mpr ⟨b, (spec a).2 b, rfl⟩⟩
  have distinct : (l.flatMap fun a => (row a).map (Sigma.mk a)).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_, nodup.imp fun {a b} ne x hx y hy e => ?_⟩
    · exact (spec a).1.map _ fun x y ne e => ne (eq_of_heq (Sigma.mk.inj e).2)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst e)
  rw [total_list distinct all, total_list nodup mem]
  clear all distinct mem nodup
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.sum_cons, sum_append, ih]
    congr 1
    rw [List.map_map]
    rfl

theorem total_prod [Listed α] [Listed β] (f : α × β → Int) :
    total f = total fun a => total fun b => f (a, b) := by
  rw [← total_bij (pairs α β).symm, total_sigma]
  rfl

theorem total_comm [Listed α] [Listed β] (f : α → β → Int) :
    (total fun a => total fun b => f a b) = total fun b => total fun a => f a b := by
  rw [← total_prod fun p => f p.1 p.2, ← total_prod fun p : β × α => f p.2 p.1]
  exact total_bij ⟨fun p : α × β => (p.2, p.1), fun p => (p.2, p.1), fun _ => rfl, fun _ => rfl⟩
    fun p : β × α => f p.2 p.1

theorem total_sum [Listed α] [Listed β] (f : α ⊕ β → Int) :
    total f = (total fun a => f (.inl a)) + total fun b => f (.inr b) := by
  obtain ⟨l, dl, ml⟩ := ‹Listed α›
  obtain ⟨k, dk, mk⟩ := ‹Listed β›
  rw [total_list dl ml, total_list dk mk, total_list (l := l.map .inl ++ k.map .inr)
    (List.nodup_append.mpr ⟨dl.map _ fun _ _ ne h => ne (Sum.inl.inj h),
      dk.map _ fun _ _ ne h => ne (Sum.inr.inj h), by simp⟩)
    (fun x => by cases x <;> simp [ml, mk]), List.map_append, sum_append, List.map_map, List.map_map]
  rfl

theorem total_unit (f : Unit → Int) : total f = f () := by
  rw [total_list (l := [()]) (by simp) (by simp)]
  simp

theorem total_option [Listed α] (f : Option α → Int) :
    total f = f none + total fun a => f (some a) := by
  rw [← total_bij (optional α).symm, total_sum, total_unit]
  rfl

theorem total_empty (f : Empty → Int) : total f = 0 := by
  rw [total_list (l := []) .nil nofun]
  rfl

/-- Group a sum by the value of a function. -/
theorem total_fibres [Listed α] [Listed β] (p : α → β) (f : α → Int) :
    total f = total fun b => total fun x : { x // p x = b } => f x.val := by
  rw [← total_sigma fun t : Σ b, { x // p x = b } => f t.2.val]
  exact (total_bij (⟨fun t => t.2.val, fun x => ⟨p x, x, rfl⟩, fun ⟨_, _, rfl⟩ => rfl, fun _ => rfl⟩ :
    Bij (Σ b, { x // p x = b }) α) f).symm

/-- A sum with one possible nonzero value. -/
theorem total_single [Listed α] (a : α) (f : α → Int) (h : ∀ x, x ≠ a → f x = 0) :
    total f = f a := by
  classical
  obtain ⟨l, nodup, mem⟩ := ‹Listed α›
  rw [total_list nodup mem]
  have : (l.map f).sum = if a ∈ l then f a else 0 := by
    clear mem
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.nodup_cons] at nodup
      rw [List.map_cons, List.sum_cons, ih nodup.2]
      by_cases e : x = a
      · subst e
        simp [nodup.1]
      · simp [h x e, Ne.symm e]
  rw [this, ite_eq_left (mem a)]

open Classical in
theorem total_if [Listed α] (P : α → Prop) (f : α → Int) :
    (total fun x => if P x then f x else 0) = total fun x : { x // P x } => f x.val := by
  rw [total_fibres (fun x => decide (P x))]
  rw [total_list (α := Bool) (l := [true, false]) (by simp) (by simp)]
  have off : (total fun x : { x // decide (P x) = false } => if P x.val then f x.val else 0) = 0 :=
    (total_congr fun x => ite_eq_right (of_decide_eq_false x.property)).trans total_zero
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, off, Int.add_zero]
  rw [← total_bij (⟨fun x => ⟨x.val, decide_eq_true x.property⟩,
    fun x => ⟨x.val, of_decide_eq_true x.property⟩, fun _ => rfl, fun _ => rfl⟩ :
      Bij { x // P x } { x // decide (P x) = true })]
  exact total_congr fun x => ite_eq_left x.property

theorem card_fin (n : Nat) : card (Fin n) = n := by
  rw [card, total_list (List.nodup_finRange n) List.mem_finRange]
  have (l : List (Fin n)) : (l.map fun _ => (1 : Int)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  rw [this, List.length_finRange]

theorem card_empty (h : α → False) [Listed α] : card α = 0 :=
  (card_bij ⟨fun x => (h x).elim, nofun, fun x => (h x).elim, nofun⟩).trans (total_empty _)

theorem card_size [Listed α] {n : Nat} : card α = n ↔ Size α n := by
  constructor
  · intro h
    obtain ⟨l, nodup, mem⟩ := ‹Listed α›
    have rank (x : α) := List.mem_iff_getElem.mp (mem x)
    let r (x : α) : Fin l.length := ⟨_, Classical.choose (Classical.choose_spec (rank x))⟩
    have spec (x : α) : l[r x] = x := Classical.choose_spec (Classical.choose_spec (rank x))
    have size : Size α l.length := ⟨r, fun i => l[i], spec, fun i =>
      Fin.ext ((nodup.getElem_inj (hi := (r l[i]).isLt) (hj := i.isLt)).mp (spec l[i]))⟩
    have : n = l.length := by
      obtain ⟨e⟩ := size
      have := h.symm.trans ((card_bij e).trans (card_fin _))
      omega
    rwa [this]
  · intro ⟨e⟩
    exact (card_bij e).trans (card_fin n)

end Canon.QuarticCounts
