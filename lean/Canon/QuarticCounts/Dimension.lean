import Canon.QuarticCounts.Diagrams
import Canon.QuarticCounts.Rank

/-!
# Dimensions of spaces of contractions

A contraction pairs one local tensor for each vertex with a matching of the
slots. Its coefficients are functions of a choice of basis vector at each
vertex and a matching. The vertex and slot permutations act on these
functions. `contraction_dimension` constructs a basis of the invariant
functions whose size is the group average computed by elimination.
-/

namespace Canon.QuarticCounts

open CycleSymmetry (Bij)

variable {D : Type} [Listed D]

/-! ## Products of sums -/

private def firstOf (n : Nat) : Bij (Option (Fin n)) (Fin (n + 1)) where
  toFun v := v.elim 0 Fin.succ
  inv := Fin.cases none some
  left v := by cases v <;> rfl
  right v := by refine Fin.cases ?_ (fun _ => ?_) v <;> rfl

private def splitFunction (n : Nat) (D : Type) : Bij (D × (Fin n → D)) (Fin (n + 1) → D) where
  toFun w := Fin.cases w.1 w.2
  inv w := (w 0, fun i => w i.succ)
  left _ := rfl
  right _ := funext fun v => by refine Fin.cases ?_ (fun _ => ?_) v <;> rfl

private theorem product_succ {n : Nat} (f : Fin (n + 1) → Int) :
    product f = f 0 * product fun i : Fin n => f i.succ := by
  rw [← product_bij (firstOf n), product_option]
  rfl

private theorem product_none (f : Fin 0 → Int) : product f = 1 := by
  rw [product_list (l := []) .nil nofun]
  rfl

/-- A product of sums is a sum over functions. -/
private theorem total_functions : ∀ {n : Nat} (f : Fin n → D → Int),
    (total fun w : Fin n → D => product fun v => f v (w v)) = product fun v => total (f v)
  | 0, f => by
    rw [product_none, total_single (fun v : Fin 0 => nomatch v) _
      fun w ne => absurd (funext nofun) ne, product_none]
  | n + 1, f => by
    rw [← total_bij (splitFunction n D), total_prod, product_succ,
      ← total_functions fun v => f v.succ, ← total_mul_right]
    refine total_congr fun d => ?_
    rw [← total_mul]
    refine total_congr fun w => ?_
    rw [product_succ]
    rfl

private theorem product_mul : ∀ {n : Nat} (f g : Fin n → Int),
    (product fun v => f v * g v) = product f * product g
  | 0, f, g => by simp only [product_none]; rfl
  | n + 1, f, g => by rw [product_succ, product_succ, product_succ, product_mul]; grind

private theorem product_zero : ∀ {n : Nat} (f : Fin n → Int) (v : Fin n), f v = 0 → product f = 0
  | n + 1, f, v, h => by
    rw [product_succ]
    revert h
    refine Fin.cases (fun h => ?_) (fun i h => ?_) v
    · rw [h, Int.zero_mul]
    · rw [product_zero (fun i => f i.succ) i h, Int.mul_zero]

private theorem product_one : ∀ {n : Nat} (f : Fin n → Int), (∀ v, f v = 1) → product f = 1
  | 0, f, _ => product_none f
  | n + 1, f, h => by rw [product_succ, h, product_one _ fun v => h _]; rfl

/-! ## The action on contractions -/

/-- A basis label at every vertex and a matching of the slots. -/
abbrev Contraction (D : Type) (n : Nat) := (Fin n → D) × Matching (Fin n × Fin 4)

open Classical in
/-- The matrix of a group element on tensors paired with matchings. -/
noncomputable def Representation.operator (R : Representation D) {n : Nat} (g : Wreath (Fin n))
    (x y : Contraction D n) : Int :=
  if x.2 = (relabelling (Fin n)).act g y.2 then
    product fun v => R.entry (g.2 v) (x.1 (g.1 v)) (y.1 v) else 0

/-- A function of the labels that every group element preserves. -/
def Representation.Invariant (R : Representation D) {n : Nat} (f : Contraction D n → Rat) : Prop :=
  ∀ g x, (ratTotal fun y => (R.operator g x y : Rat) * f y) = f x

variable (R : Representation D) {n : Nat}

open Classical in
private theorem operator_mul (g h : Wreath (Fin n)) (x z : Contraction D n) :
    R.operator ((relabelling (Fin n)).mul g h) x z =
      total fun y => R.operator g x y * R.operator h y z := by
  rw [total_prod]
  have inner (w : Fin n → D) : (total fun m : Matching (Fin n × Fin 4) =>
      R.operator g x (w, m) * R.operator h (w, m) z) =
      if x.2 = (relabelling (Fin n)).act g ((relabelling (Fin n)).act h z.2) then
        (product fun v => R.entry (g.2 v) (x.1 (g.1 v)) (w v)) *
          product fun v => R.entry (h.2 v) (w (h.1 v)) (z.1 v) else 0 := by
    rw [total_single ((relabelling (Fin n)).act h z.2)]
    · simp only [Representation.operator, ite_true]
      split
      · rfl
      · exact Int.zero_mul _
    · intro m ne
      simp only [Representation.operator, ne, ite_false, Int.mul_zero]
  rw [total_congr inner, Representation.operator, (relabelling (Fin n)).act_mul]
  split
  · -- Collect both factors at each vertex and sum over the label between them.
    let label : Bij (Fin n → D) (Fin n → D) :=
      ⟨fun w v => w (h.1.inv v), fun w v => w (h.1 v),
        fun w => funext fun v => congrArg w (h.1.left v),
        fun w => funext fun v => congrArg w (h.1.right v)⟩
    rw [← total_bij label]
    have each (w : Fin n → D) :
        (product fun v => R.entry (g.2 v) (x.1 (g.1 v)) (label w v)) *
          (product fun v => R.entry (h.2 v) (label w (h.1 v)) (z.1 v)) =
        product fun v => R.entry (g.2 (h.1 v)) (x.1 (g.1 (h.1 v))) (w v) *
          R.entry (h.2 v) (w v) (z.1 v) := by
      have back (v : Fin n) : label w (h.1 v) = w v := congrArg w (h.1.left v)
      rw [← product_bij h.1, product_mul]
      simp only [back]
    rw [total_congr each, total_functions fun v d =>
      R.entry (g.2 (h.1 v)) (x.1 (g.1 (h.1 v))) d * R.entry (h.2 v) d (z.1 v)]
    exact product_congr fun v => R.mul _ _ _ _
  · exact total_zero.symm

open Classical in
private theorem operator_one (x y : Contraction D n) :
    R.operator (relabelling (Fin n)).one x y = if y = x then 1 else 0 := by
  rw [Representation.operator, (relabelling (Fin n)).act_one]
  by_cases h : y = x
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact product_one _ fun v => R.one _
  · rw [ite_eq_right h]
    split
    · next hm =>
      have : x.1 ≠ y.1 := fun e => h (Prod.ext e.symm hm.symm)
      obtain ⟨v, hv⟩ := Classical.not_forall.mp fun k => this (funext k)
      exact product_zero _ v (R.off _ _ hv)
    · rfl

/-- The trace of a group element pairs its tensor trace with fixed matchings. -/
private theorem operator_trace (g : Wreath (Fin n)) : (total fun x => R.operator g x x) =
    R.trace g * card { m // (relabelling (Fin n)).act g m = m } := by
  classical
  rw [total_prod, Representation.trace, ← total_mul_right]
  refine total_congr fun w => ?_
  rw [card, ← total_if (fun m => (relabelling (Fin n)).act g m = m) fun _ => 1, ← total_mul]
  refine total_congr fun m => ?_
  rw [Representation.operator]
  by_cases h : (relabelling (Fin n)).act g m = m
  · rw [ite_eq_left h.symm, ite_eq_left h, Int.mul_one]
  · rw [ite_eq_right fun e => h e.symm, ite_eq_right h, Int.mul_zero]

/-! ## Averaging -/

private noncomputable def groupSize (n : Nat) : Rat := (card (Wreath (Fin n)) : Rat)

private theorem size_ne (n : Nat) : groupSize n ≠ 0 := by
  have : 0 < 24 ^ n * CycleSymmetry.factorial n := by
    refine Nat.mul_pos (Nat.pow_pos (by decide)) ?_
    induction n with
    | zero => exact Nat.one_pos
    | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
  rw [groupSize, card_wreath]
  exact_mod_cast Nat.ne_of_gt this

private noncomputable def averaging (x y : Contraction D n) : Rat :=
  (groupSize n)⁻¹ * ratTotal fun g : Wreath (Fin n) => (R.operator g x y : Rat)

/-- Multiplying by a group element permutes the summands of the average. -/
private def translate (g : Wreath (Fin n)) : Bij (Wreath (Fin n)) (Wreath (Fin n)) :=
  let A := relabelling (Fin n)
  ⟨A.mul g, A.mul (A.inv g),
    fun h => by rw [← A.mul_assoc, A.inv_mul]; rfl,
    fun h => by rw [← A.mul_assoc, A.mul_inv]; rfl⟩

private theorem operator_averaging (g : Wreath (Fin n)) (x y : Contraction D n) :
    (ratTotal fun z => (R.operator g x z : Rat) * averaging R z y) = averaging R x y := by
  calc (ratTotal fun z => (R.operator g x z : Rat) * averaging R z y)
      = (groupSize n)⁻¹ * ratTotal fun h => ((R.operator (translate g h) x y : Int) : Rat) := by
        rw [← ratTotal_mul]
        refine (ratTotal_congr fun z => ?_).trans ((ratTotal_comm fun z h =>
          (groupSize n)⁻¹ * ((R.operator g x z : Rat) * (R.operator h z y : Rat))).trans
            (ratTotal_congr fun h => ?_))
        · rw [averaging, ratTotal_mul, ratTotal_mul]
          grind
        · rw [ratTotal_mul, show translate g h = (relabelling (Fin n)).mul g h from rfl,
            operator_mul, ratTotal_cast]
          simp only [Rat.intCast_mul]
    _ = averaging R x y := by
        rw [ratTotal_bij (translate g) fun h => (R.operator h x y : Rat)]
        rfl

private theorem card_total : (ratTotal fun _ : Wreath (Fin n) => (1 : Rat)) = groupSize n := by
  rw [groupSize, card, ratTotal_cast]
  rfl

private theorem averaging_mul (x : Contraction D n) (f : Contraction D n → Rat) :
    (ratTotal fun y => averaging R x y * f y) = (groupSize n)⁻¹ *
      ratTotal fun g : Wreath (Fin n) => ratTotal fun y => (R.operator g x y : Rat) * f y := by
  rw [ratTotal_comm, ← ratTotal_mul]
  refine ratTotal_congr fun y => ?_
  rw [averaging, ratTotal_mul_right, Rat.mul_assoc]

private theorem constant_average (a : Rat) :
    (groupSize n)⁻¹ * (ratTotal fun _ : Wreath (Fin n) => a) = a := by
  have h : (ratTotal fun _ : Wreath (Fin n) => a) = a * groupSize n := by
    rw [← card_total, ← ratTotal_mul]
    exact ratTotal_congr fun _ => (Rat.mul_one a).symm
  rw [h]
  have := size_ne n
  grind

/-- **Dimension of the contractions.** The group average is a natural number
`k`, and the invariant functions have an explicit basis of `k` members. -/
theorem contraction_dimension (R : Representation D) (n : Nat) :
    ∃ k : Nat, average R n [] = k ∧ HasDimension (R.Invariant (n := n)) k := by
  have idem (x y : Contraction D n) :
      (ratTotal fun z => averaging R x z * averaging R z y) = averaging R x y := by
    rw [averaging_mul, ratTotal_congr fun g => operator_averaging R g x y, constant_average]
  obtain ⟨k, trace, b, hb, basis⟩ := idempotent_dimension (averaging R (n := n)) idem
  -- The image of the average is the space of invariant functions.
  have image (f : Contraction D n → Rat) :
      (∀ x, (ratTotal fun y => averaging R x y * f y) = f x) ↔ R.Invariant f := by
    constructor
    · intro h g x
      calc (ratTotal fun y => (R.operator g x y : Rat) * f y)
          = ratTotal fun y => ratTotal fun z =>
              (R.operator g x y : Rat) * averaging R y z * f z := ratTotal_congr fun y => by
            rw [← h y, ← ratTotal_mul]
            exact ratTotal_congr fun z => (Rat.mul_assoc ..).symm
        _ = f x := by
            rw [ratTotal_comm, ← h x]
            refine ratTotal_congr fun z => ?_
            rw [ratTotal_mul_right, operator_averaging]
    · intro h x
      rw [averaging_mul, ratTotal_congr fun g => h g x, constant_average]
  refine ⟨k, ?_, b, fun i => (image _).mp (hb i), fun f hf => basis f ((image f).mpr hf)⟩
  rw [← trace, average_eq]
  simp only [averaging]
  rw [ratTotal_mul, ratTotal_comm, Rat.div_def, Rat.mul_comm, ratTotal_cast]
  congr 1
  refine ratTotal_congr fun g => ?_
  rw [← operator_trace, ratTotal_cast]

end Canon.QuarticCounts
