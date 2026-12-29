import Canon.QuarticCounts.Elimination
import Canon.QuarticCounts.Orbits

/-!
# Diagrams and curvature contractions

`Diagram n` is the set of matchings of `4 n` slots up to permutations of the
vertices and of the slots inside each vertex. `diagram_count` computes its
size by elimination. `riemann` is the two-dimensional integral representation
of the slot permutations carried by an algebraic curvature tensor. For it the
elimination computes the average of the trace on tensors paired with matchings.
-/

namespace Canon.QuarticCounts

open CycleSymmetry (Bij Size)

/-! ## The group action on matchings -/

section Action

variable {V : Type}

/-- Move the slots of all vertices. -/
def Wreath.move (g : Wreath V) : Bij (V × Fin 4) (V × Fin 4) where
  toFun x := (g.1 x.1, g.2 x.1 x.2)
  inv x := (g.1.inv x.1, (g.2 (g.1.inv x.1)).inv x.2)
  left x := by simp only [g.1.left, (g.2 _).left]
  right x := Prod.ext (g.1.right _) (by
    show g.2 (g.1.inv x.1) ((g.2 (g.1.inv x.1)).inv x.2) = x.2
    exact (g.2 _).right _)

/-- Apply `h` first and then `g`. -/
private def Wreath.mul (g h : Wreath V) : Wreath V :=
  (h.1.trans g.1, fun v => (h.2 v).trans (g.2 (h.1 v)))

private theorem Wreath.move_mul (g h : Wreath V) : (g.mul h).move = h.move.trans g.move :=
  Bij.ext fun _ => rfl

/-- Permutations of vertices and slots act on matchings by relabelling. -/
def relabelling (V : Type) : Action (Wreath V) (Matching (V × Fin 4)) where
  one := (Bij.refl V, fun _ => Bij.refl _)
  mul := Wreath.mul
  inv g := (g.1.symm, fun v => (g.2 (g.1.inv v)).symm)
  mul_assoc _ _ _ := rfl
  mul_one _ := rfl
  mul_inv g := Prod.ext (Bij.ext g.1.right) (funext fun v => Bij.ext (g.2 (g.1.inv v)).right)
  inv_mul g := Prod.ext (Bij.ext g.1.left) (funext fun v => Bij.ext fun s => by
    show (g.2 (g.1.inv (g.1 v))).inv (g.2 v s) = s
    rw [g.1.left, (g.2 v).left])
  act g m := m.map g.move
  act_one _ := rfl
  act_mul g h m := by rw [g.move_mul h]; rfl

theorem fixed_iff (g : Wreath V) (m : Matching (V × Fin 4)) :
    (relabelling V).act g m = m ↔ ∀ x, m.mate (g.move x) = g.move (m.mate x) := by
  constructor
  · intro h x
    have := congrArg (·.mate (g.move x)) h
    simp only [relabelling, Matching.map, g.move.left] at this
    exact this.symm
  · intro h
    refine Matching.ext fun x => ?_
    show g.move (m.mate (g.move.inv x)) = m.mate x
    rw [← h, g.move.right]

/-- Matchings of `4 n` slots up to relabelling vertices and slots. -/
abbrev Diagram (n : Nat) := Quotient (relabelling (Fin n)).orbits

variable [Listed V]

private def layers (V : Type) : Bij (Layers fun _ : V => 0) (V × Fin 4) where
  toFun x := (x.vertex, x.slot)
  inv x := ⟨x.1, 0, Nat.le_refl 0, x.2⟩
  left x := Layers.ext rfl (Nat.le_zero.mp x.bound).symm rfl
  right _ := rfl

private theorem card_stable (g : Wreath V) :
    card (Fixed (Sum.map (advance (fun _ => 0) g) (rot []))) =
      card { m // (relabelling V).act g m = m } := by
  have e : Conjugacy (Sum.map (advance (fun _ => 0) g) (rot [])) g.move.toFun :=
    { bij := ⟨Sum.elim (layers V) nofun, fun x => .inl ((layers V).inv x), fun x => by
          cases x with
          | inl x => exact congrArg Sum.inl ((layers V).left x)
          | inr x => exact (nomatch x),
        fun x => (layers V).right x⟩
      eq := fun x => by
        cases x with
        | inl x => simp [advance, layers, Wreath.move]
        | inr x => exact nomatch x }
  rw [e.card_fixed]
  exact card_bij ⟨fun m => ⟨m.val, (fixed_iff g m.val).mpr m.property⟩,
    fun m => ⟨m.val, (fixed_iff g m.val).mp m.property⟩, fun _ => rfl, fun _ => rfl⟩

theorem card_wreath (n : Nat) :
    card (Wreath (Fin n)) = (24 ^ n * CycleSymmetry.factorial n : Nat) := by
  have : Size Slots 24 := CycleSymmetry.permutation_order 4
  rw [Nat.mul_comm]
  exact card_size.mpr (Size.prod (CycleSymmetry.permutation_order n) (Size.power this n))

/-- The average pairs the trace of each group element with its fixed matchings. -/
theorem average_eq {D : Type} [Listed D] (R : Representation D) (n : Nat) :
    average R n [] = (total fun g : Wreath (Fin n) => R.trace g *
      card { m // (relabelling (Fin n)).act g m = m } : Int) / (card (Wreath (Fin n)) : Rat) := by
  rw [average, card_wreath, groupSum, weighted]
  congr 3
  funext g
  rw [card_stable]

end Action

/-! ## Characters -/

private def quadruples : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  ((List.finRange 4).flatMap fun a => (List.finRange 4).flatMap fun b =>
    (List.finRange 4).flatMap fun c => (List.finRange 4).map fun d => (a, b, c, d)).filter
      fun q => [q.1, q.2.1, q.2.2.1, q.2.2.2].Nodup

private def table (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (x : Fin 4) : Fin 4 :=
  if x = 0 then q.1 else if x = 1 then q.2.1 else if x = 2 then q.2.2.1 else q.2.2.2

private def values (p : Slots) : Fin 4 × Fin 4 × Fin 4 × Fin 4 := (p 0, p 1, p 2, p 3)

private theorem table_values (p : Slots) : table (values p) = p.toFun := by
  funext x
  match x with
  | 0 | 1 | 2 | 3 => rfl

private theorem values_mem (p : Slots) : values p ∈ quadruples := by
  refine List.mem_filter.mpr ⟨by simp [values, List.mem_finRange], ?_⟩
  simp only [values, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    decide_eq_true_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, by simp⟩ <;> exact fun e => absurd (p.inj e) (by decide)

/-- A class function of a slot permutation, read from its four values. -/
private theorem total_slots (f : (Fin 4 → Fin 4) → Int) :
    (total fun p : Slots => f p.toFun) = (quadruples.map fun q => f (table q)).sum := by
  have inverse : ∀ q ∈ quadruples, ∃ r ∈ quadruples,
      (∀ x, table r (table q x) = x) ∧ ∀ x, table q (table r x) = x := by decide +kernel
  have eta : ∀ q ∈ quadruples, (table q 0, table q 1, table q 2, table q 3) = q := by
    decide +kernel
  let build (q : { q // q ∈ quadruples }) : Slots :=
    ⟨table q.val, table (Classical.choose (inverse q.val q.property)),
      (Classical.choose_spec (inverse q.val q.property)).2.1,
      (Classical.choose_spec (inverse q.val q.property)).2.2⟩
  have nodup : quadruples.Nodup := by decide +kernel
  let e : Bij { q // q ∈ quadruples } Slots :=
    ⟨build, fun p => ⟨values p, values_mem p⟩, fun q => Subtype.ext (eta q.val q.property),
      fun p => Bij.ext fun x => congrFun (table_values p) x⟩
  have distinct : quadruples.attach.Nodup :=
    List.Pairwise.of_map Subtype.val (S := (· ≠ ·))
      (fun _ _ ne e => ne (congrArg Subtype.val e))
      (by rw [List.attach_map_subtype_val]; exact nodup)
  rw [← total_bij e, total_list distinct (List.mem_attach _), List.attach_map_val
    (f := fun q => f (table q))]

/-- Check recorded weights by listing the character of all 24 permutations. -/
private theorem records_of_list {D : Type} [Listed D] {R : Representation D} {K : Kind}
    (trace : (Fin 4 → Fin 4) → Int) (hR : ∀ p : Slots, R.character p = trace p.toFun)
    (l : List (Int × List Nat))
    (hl : (quadruples.map fun q => (trace (table q), cycleType (table q))).Perm l)
    (hK : ∀ f, Kind.sum l f = K.sum f) : Records K R := fun f => by
  rw [← hK, total_congr fun p => congrArg (· * f (slotType p)) (hR p)]
  refine (total_slots fun g => trace g * f (cycleType g)).trans ?_
  rw [Kind.sum, ← perm_sum (hl.map _), List.map_map]
  rfl

/-! ### Scalar vertices -/

/-- Interchangeable slots, with every permutation acting as the identity. -/
noncomputable def scalar : Representation Unit where
  entry _ _ _ := 1
  one _ := rfl
  off _ _ ne := absurd rfl ne
  mul _ _ _ _ := ((total_unit fun _ => 1 * 1).trans (Int.one_mul 1)).symm

/-- The number of slot permutations of each cycle type. -/
def scalarKind : Kind := [(1, [1, 1, 1, 1]), (6, [1, 1, 2]), (3, [2, 2]), (8, [1, 3]), (6, [4])]

theorem scalar_records : Records scalarKind scalar :=
  records_of_list (fun _ => 1) (fun _ => total_unit fun _ => 1)
    (List.replicate 1 (1, [1, 1, 1, 1]) ++ List.replicate 6 (1, [1, 1, 2]) ++
      List.replicate 3 (1, [2, 2]) ++ List.replicate 8 (1, [1, 3]) ++ List.replicate 6 (1, [4]))
    (by decide +kernel) fun f => by
      simp only [Kind.sum, scalarKind, List.replicate, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

/-! ### Curvature vertices -/

/-- The image of the pairing `{0, k + 1}` and its complement. Two slots lie in
the same part of pairing `k` when the exclusive or of their indices is `k + 1`. -/
private def pairing (f : Fin 4 → Fin 4) (k : Fin 3) : Fin 3 :=
  Fin.ofNat 3 (((f 0).val ^^^ (f k.succ).val) - 1)

/-- The matrix entries on the differences `e_0 - e_2` and `e_1 - e_2` of the
three pairings. -/
private def curvatureEntry (f : Fin 4 → Fin 4) (i j : Fin 2) : Int :=
  (if pairing f j.castSucc = i.castSucc then 1 else 0) - if pairing f 2 = i.castSucc then 1 else 0

private theorem total_two (f : Fin 2 → Int) : total f = f 0 + f 1 := by
  rw [total_list (l := [0, 1]) (by decide) (by decide)]
  simp

private theorem curvature_mul : ∀ p ∈ quadruples, ∀ q ∈ quadruples, ∀ i k : Fin 2,
    curvatureEntry (fun x => table q (table p x)) i k =
      curvatureEntry (table q) i 0 * curvatureEntry (table p) 0 k +
        curvatureEntry (table q) i 1 * curvatureEntry (table p) 1 k := by decide +kernel

/-- The representation `(2, 2)` of the slot permutations, on integer
combinations of the three pairings with coefficients that add up to zero. -/
noncomputable def riemann : Representation (Fin 2) where
  entry p := curvatureEntry p.toFun
  one := by decide
  off := by decide
  mul p q i k := by
    have h := curvature_mul _ (values_mem p) _ (values_mem q) i k
    rw [table_values, table_values] at h
    rw [total_two]
    exact h

/-- Character values times class sizes for the curvature representation. -/
def riemannKind : Kind := [(2, [1, 1, 1, 1]), (6, [2, 2]), (-8, [1, 3])]

theorem riemann_records : Records riemannKind riemann :=
  records_of_list (fun f => curvatureEntry f 0 0 + curvatureEntry f 1 1)
    (fun _ => total_two _)
    (List.replicate 1 (2, [1, 1, 1, 1]) ++ List.replicate 6 (0, [1, 1, 2]) ++
      List.replicate 3 (2, [2, 2]) ++ List.replicate 8 (-1, [1, 3]) ++ List.replicate 6 (0, [4]))
    (by decide +kernel) fun f => by
      simp only [Kind.sum, riemannKind, List.replicate, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

/-! ## Results -/

private theorem scalar_trace {V : Type} [Listed V] (g : Wreath V) : scalar.trace g = 1 := by
  have one : (product fun _ : V => (1 : Int)) = 1 := by
    obtain ⟨l, nodup, mem⟩ := ‹Listed V›
    rw [product_list nodup mem]
    clear nodup mem
    induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  rw [Representation.trace, total_single (fun _ => ()) _ fun w ne => absurd rfl ne]
  exact one

/-- For scalar vertices the average is the number of diagrams. -/
theorem scalar_average (n : Nat) : average scalar n [] = card (Diagram n) := by
  have pos : (card (Wreath (Fin n)) : Rat) ≠ 0 := by
    have : 0 < 24 ^ n * CycleSymmetry.factorial n := by
      refine Nat.mul_pos (Nat.pow_pos (by decide)) ?_
      induction n with
      | zero => exact Nat.one_pos
      | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
    rw [card_wreath]
    exact_mod_cast Nat.ne_of_gt this
  rw [average_eq, total_congr fun g => by rw [scalar_trace, Int.one_mul],
    (relabelling (Fin n)).burnside, Rat.intCast_mul]
  grind

/-- **Scalar counts.** Elimination computes the number of matchings of `4 n`
slots up to permutations of the vertices and of the slots of each vertex. -/
theorem diagram_count {top n : Nat} (le : n ≤ top) :
    (scalarKind.series top)[n]? = some (card (Diagram n) : Rat) := by
  rw [series_exact scalar_records (by decide) le, scalar_average]

/-- **Curvature counts.** Elimination computes the average, over the vertex and
slot permutations, of the trace on curvature tensors times the number of fixed
matchings. This is the dimension of the space of invariant contractions. -/
theorem curvature_count {top n : Nat} (le : n ≤ top) :
    (riemannKind.series top)[n]? = some (average riemann n []) :=
  series_exact riemann_records (by decide) le

/-- The number of members of `Diagram n`, with an explicit bijection. -/
theorem diagram_size {top n k : Nat} (le : n ≤ top) (h : (scalarKind.series top)[n]? = some (k : Rat)) :
    Size (Diagram n) k := by
  rw [diagram_count le] at h
  refine card_size.mp ?_
  exact_mod_cast Option.some.inj h

end Canon.QuarticCounts
