import Canon.TensorWritten

/-!
# Relations commute with graded layout

Reordering unequal keys affects just the sign. Slot moves and exchanges
of adjacent equal keys remain elementary moves after stable insertion,
and dummy changes commute with the entire sort.
-/

namespace Canon.Tensor

variable {d : Context} {xs ys : List Factor} {b : Bool}

private theorem insert_comm (x y : Factor) (lt : key d y < key d x) (zs : List Factor) :
    insert d x (insert d y zs) = insert d y (insert d x zs) := by
  induction zs with
  | nil => simp [insert,Nat.not_le.mpr lt,Nat.le_of_lt lt]
  | cons z zs ih =>
    by_cases small : key d x ≤ key d z
    · have le := Nat.le_trans (Nat.le_of_lt lt) small
      simp only [insert,ite_eq_left le,ite_eq_left small,ite_eq_right (Nat.not_le.mpr lt),
        ite_eq_left (Nat.le_of_lt lt)]
    · by_cases mid : key d y ≤ key d z
      · simp only [insert,ite_eq_left mid,ite_eq_right small,ite_eq_right (Nat.not_le.mpr lt)]
      · simp only [insert,ite_eq_right mid,ite_eq_right small,ih]

theorem SortPath.layout_eq (h : SortPath d xs ys b) : layout d xs = layout d ys := by
  induction h with
  | refl => rfl
  | head _ _ ih => rw [layout,layout,ih]
  | swap x y fs lt => exact insert_comm _ _ lt _
  | trans _ _ left right => exact left.trans right

private theorem insert_slot (f : Factor) (g : SlotMove) (hg : g ∈ (d.kind f.kind).moves)
    (xs : List Factor) : LocalMove d (insert d f xs) (insert d (f.pull g) xs) g.negative := by
  induction xs with
  | nil => exact .slot _ _ _ hg
  | cons z zs ih =>
    rw [insert,insert,show key d (f.pull g) = key d f from rfl]
    split
    · exact .slot _ _ _ hg
    · exact .head _ ih

private theorem insert_pair (k : Nat) (u v : Word) (commute : (d.kind k).ordered = false)
    (xs : List Factor) :
    LocalMove d (insert d ⟨k,u⟩ (insert d ⟨k,v⟩ xs))
      (insert d ⟨k,v⟩ (insert d ⟨k,u⟩ xs)) (d.kind k).odd := by
  induction xs with
  | nil =>
    simp only [insert,key,Nat.le_refl,ite_true]
    exact .exchange _ _ _ _ commute
  | cons z zs ih =>
    have eq : key d ⟨k,v⟩ = key d ⟨k,u⟩ := rfl
    by_cases le : key d ⟨k,u⟩ ≤ key d z
    · simp only [insert,eq,ite_eq_left le,Nat.le_refl,ite_true]
      exact .exchange _ _ _ _ commute
    · simp only [insert,eq,ite_eq_right le]
      exact .head _ ih

private theorem LocalMove.with_insert (h : LocalMove d xs ys b) (z : Factor) :
    LocalMove d (insert d z xs) (insert d z ys) b := by
  induction h with
  | slot f gs g m =>
    rw [insert,insert,show key d (f.pull g) = key d f from rfl]
    split
    · exact .head _ (.slot _ _ _ m)
    · exact .slot _ _ _ m
  | exchange k u v gs commute =>
    have eq : key d ⟨k,v⟩ = key d ⟨k,u⟩ := rfl
    by_cases le : key d z ≤ key d ⟨k,u⟩
    · simp only [insert,eq,ite_eq_left le]
      exact .head _ (.exchange _ _ _ _ commute)
    · simp only [insert,eq,ite_eq_right le]
      exact .exchange _ _ _ _ commute
  | head x h ih =>
    rw [insert,insert]
    split
    · exact .head _ (.head _ h)
    · exact .head _ ih

theorem LocalMove.layout_move (h : LocalMove d xs ys b) :
    LocalMove d (layout d xs) (layout d ys) b := by
  induction h with
  | slot f gs g hg => exact insert_slot _ _ hg _
  | exchange k u v gs commute => exact insert_pair _ _ _ commute _
  | head x _ ih => exact ih.with_insert x

theorem layout_names (d : Context) (r : Rule) (xs : List Factor) :
    layout d (xs.map (Factor.rename r)) = (layout d xs).map (Factor.rename r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,layout,layout,ih]
    generalize layout d xs = zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.map_cons,insert,insert]
      change (if key d x ≤ key d z then _ else _) = _
      split <;> simp only [List.map_cons,ih]

theorem kind_orientation (eq : xs.map Factor.kind = ys.map Factor.kind) :
    orientation d xs = orientation d ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eq
      have count (test : Nat → Bool) : xs.countP (test ∘ Factor.kind) =
          ys.countP (test ∘ Factor.kind) := by
        rw [← List.countP_map,← List.countP_map,tail]
      rw [orientation,orientation,ih tail]
      have hit := count (fun k => decide ((if (d.kind k).ordered then 0 else k+1) <
          key d y) && ((d.kind y.kind).odd && (d.kind k).odd))
      simp only [crossings,key,crossing,head]
      exact congrArg (fun n => orientation d ys ^^ decide (n % 2 = 1)) hit

theorem kind_sorted (eq : xs.map Factor.kind = ys.map Factor.kind)
    (sorted : ys.Pairwise (before d)) : xs.Pairwise (before d) := by
  let rel (i j : Nat) := key d ⟨i,[]⟩ ≤ key d ⟨j,[]⟩
  have h : (ys.map Factor.kind).Pairwise rel := List.pairwise_map.mpr sorted
  rw [← eq] at h
  exact (List.pairwise_map (R := rel) (f := Factor.kind)).mp h

end Canon.Tensor
