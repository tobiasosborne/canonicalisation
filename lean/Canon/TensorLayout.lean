import Canon.TensorData

/-!
# Normal order of a graded product

Ordered factors retain their written sequence. Every commuting kind has
its own key after that sequence. Sorting is stable within a key. The sign
is the parity of the inversions between two odd factors.
-/

namespace Canon.Tensor

variable (d : Context)

def key (f : Factor) : Nat := if (d.kind f.kind).ordered then 0 else f.kind + 1

def crossing (f g : Factor) : Bool := (d.kind f.kind).odd && (d.kind g.kind).odd

def before (f g : Factor) := key d f ≤ key d g

def insert (f : Factor) : List Factor → List Factor
  | [] => [f]
  | g::gs =>
    if key d f ≤ key d g then f::g::gs else g :: insert f gs

def layout : List Factor → List Factor
  | [] => []
  | f::fs => insert d f (layout fs)

def crossings (f : Factor) (ys : List Factor) : Bool :=
  decide (ys.countP (fun g => decide (key d g < key d f) && crossing d f g) % 2 = 1)

def orientation : List Factor → Bool
  | [] => false
  | f::fs => orientation fs ^^ crossings d f fs

/-- Adjacent strict inversions suffice to reach the layout. Equal keys
are never interchanged here, even when both factors have odd grade. -/
inductive SortPath : List Factor → List Factor → Bool → Prop where
  | refl (xs) : SortPath xs xs false
  | head (x) {xs ys b} : SortPath xs ys b → SortPath (x::xs) (x::ys) b
  | swap (x y xs) (h : key d y < key d x) : SortPath (x::y::xs) (y::x::xs) (crossing d x y)
  | trans {xs ys zs b c} : SortPath xs ys b → SortPath ys zs c → SortPath xs zs (b ^^ c)

variable {d} {xs ys : List Factor} {b : Bool}

theorem SortPath.perm (h : SortPath d xs ys b) : ys.Perm xs := by
  induction h with
  | refl => exact .refl _
  | head _ _ ih => exact .cons _ ih
  | swap => exact .swap _ _ _
  | trans _ _ left right => exact right.trans left

/-- Each ordered block and each equal-kind subsequence retains its order. -/
theorem SortPath.stable (h : SortPath d xs ys b) (k : Nat) :
    ys.filter (fun f => key d f == k) = xs.filter (fun f => key d f == k) := by
  induction h with
  | refl => rfl
  | head x _ ih => simp only [List.filter_cons, ih]
  | swap x y fs lt =>
    simp only [List.filter_cons, beq_iff_eq]
    split <;> split <;> first | rfl | omega
  | trans _ _ left right => exact right.trans left

private theorem insert_sorted {x : Factor} (h : xs.Pairwise (before d)) :
    (insert d x xs).Pairwise (before d) := by
  induction xs with
  | nil => simp [insert]
  | cons y ys ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp h
    rw [insert]
    split
    · rename_i xy
      apply List.pairwise_cons.mpr
      exact ⟨List.forall_mem_cons.mpr ⟨xy, fun z hz => Nat.le_trans xy (le z hz)⟩, h⟩
    · rename_i xy
      have contain (zs : List Factor) : ∀ v ∈ insert d x zs, v = x ∨ v ∈ zs := by
        induction zs with
        | nil => simp [insert]
        | cons z zs ih =>
          rw [insert]
          split
          · simp
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | mem
            · exact .inr (.head _)
            · exact (ih _ mem).imp_right (.tail _)
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih tail⟩
      rcases contain _ z hz with rfl | mem
      · exact Nat.le_of_not_ge xy
      · exact le z mem

theorem layout_sorted (d : Context) (xs : List Factor) :
    (layout d xs).Pairwise (before d) := by
  induction xs with
  | nil => simp [layout]
  | cons x xs ih => exact insert_sorted ih

theorem crossings_cons (x y : Factor) (ys : List Factor) :
    crossings d x (y::ys) =
      ((decide (key d y < key d x) && crossing d x y) ^^ crossings d x ys) := by
  simp only [crossings, List.countP_cons]
  cases (decide (key d y < key d x) && crossing d x y) <;> simp
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem SortPath.parity (h : SortPath d xs ys b) :
    orientation d xs = (orientation d ys ^^ b) := by
  induction h with
  | refl => simp
  | @head x xs ys b path ih =>
    have same : crossings d x ys = crossings d x xs := by
      unfold crossings
      rw [path.perm.countP_eq]
    rw [orientation, orientation, same, ih, Bool.xor_assoc, Bool.xor_assoc]
    rw [Bool.xor_comm _ (crossings d x xs)]
  | swap x y fs lt =>
    simp only [orientation, crossings_cons, lt, Nat.not_lt_of_ge (Nat.le_of_lt lt),
      decide_true, decide_false, Bool.false_and, Bool.true_and, Bool.false_xor]
    cases orientation d fs <;> cases crossings d x fs <;> cases crossings d y fs <;>
      cases crossing d x y <;> rfl
  | @trans _ _ _ a c _ _ left right => rw [left, right, Bool.xor_assoc, Bool.xor_comm c a]

private theorem insert_path (x : Factor) (sorted : xs.Pairwise (before d)) :
    SortPath d (x::xs) (insert d x xs) (crossings d x xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    rw [insert]
    split
    · rename_i xy
      have zero : crossings d x (y::ys) = false := by
        have small : ∀ z ∈ y::ys, key d x ≤ key d z :=
          List.forall_mem_cons.mpr ⟨xy, fun z hz => Nat.le_trans xy (head z hz)⟩
        unfold crossings
        have miss : (y::ys).countP (fun g => decide (key d g < key d x) && crossing d x g) = 0 :=
          List.countP_eq_zero.mpr (fun z hz => by simp [Nat.not_lt_of_ge (small z hz)])
        rw [miss]
        rfl
      rw [zero]
      exact .refl _
    · rename_i gt
      have lt := Nat.lt_of_not_ge gt
      rw [crossings_cons, decide_eq_true lt, Bool.true_and]
      exact .trans (.swap _ _ _ lt) (.head _ (ih tail))

theorem layout_path (d : Context) (xs : List Factor) :
    SortPath d xs (layout d xs) (orientation d xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    have e : crossings d x (layout d xs) = crossings d x xs := by
      unfold crossings
      rw [ih.perm.countP_eq]
    rw [orientation, ← e]
    exact .trans (.head x ih) (insert_path x (layout_sorted _ _))

theorem normalized {xs : List Factor} (sorted : xs.Pairwise (before d)) :
    layout d xs = xs ∧ orientation d xs = false := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨same, bit⟩ := ih tail
    have zero : crossings d x xs = false := by
      have miss : xs.countP (fun g => decide (key d g < key d x) && crossing d x g) = 0 :=
        List.countP_eq_zero.mpr (fun z hz => by simp [Nat.not_lt_of_ge (le z hz)])
      rw [crossings, miss]
      rfl
    rw [layout, same, orientation, bit, zero]
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons y ys => exact ⟨by rw [insert, ite_eq_left (show key d x ≤ key d y from le y (.head _))], rfl⟩

end Canon.Tensor
