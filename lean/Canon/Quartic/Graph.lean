import Std

/-! Independent vertex permutation search for the scalar and curvature atlas. -/
namespace Canon.Quartic

abbrev Matrix := Nat → Nat → Nat

/-- Prefix images stored newest first. Only the lower triangle is read. -/
def PartialIso (n : Nat) (m : Matrix) (p : List Nat) : Prop :=
  p.Nodup ∧ (∀ x ∈ p, x < n) ∧
  ∀ i j, i ≤ j → j < p.length →
    m (p.length - 1 - i) (p.length - 1 - j) =
    m (p[i]?.getD 0) (p[j]?.getD 0)

def accepts (m : Matrix) (p : List Nat) (v : Nat) : Bool :=
  v ∉ p && (List.range (p.length + 1)).all fun j =>
    m p.length (p.length - j) == m v ((v :: p)[j]?.getD 0)

theorem partial_cons {n : Nat} {m : Matrix} {p : List Nat} {v : Nat} :
    PartialIso n m (v :: p) ↔ PartialIso n m p ∧ v < n ∧ accepts m p v := by
  simp only [PartialIso, List.nodup_cons, List.forall_mem_cons, List.length_cons,
    accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
    Nat.add_sub_cancel]
  constructor
  · rintro ⟨⟨fresh, nd⟩, ⟨hv, hp⟩, rows⟩
    refine ⟨⟨nd, hp, ?_⟩, hv, fresh, fun j hj => ?_⟩
    · intro i j ij hj
      simpa [Nat.sub_sub, Nat.add_comm] using rows (i+1) (j+1) (by omega) (by omega)
    · simpa using rows 0 j (Nat.zero_le _) hj
  · rintro ⟨⟨nd, hp, rows⟩, hv, fresh, last⟩
    refine ⟨⟨fresh, nd⟩, ⟨hv, hp⟩, ?_⟩
    rintro (_|i) j ij hj
    · simpa using last j hj
    · cases j with
      | zero => omega
      | succ j => simpa [Nat.sub_sub, Nat.add_comm] using rows i j (by omega) (by omega)

/-- All partial isomorphisms on the first k vertices. -/
def extensions (n : Nat) (m : Matrix) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (extensions n m k).flatMap fun p =>
    ((List.range n).filter (accepts m p)).map (· :: p)

theorem extensions_exact {n k : Nat} {m : Matrix} {p : List Nat} :
    p ∈ extensions n m k ↔ p.length = k ∧ PartialIso n m p := by
  induction k generalizing p with
  | zero =>
    cases p <;> simp [extensions, PartialIso]
  | succ k ih =>
    cases p <;> simp [extensions, ih, partial_cons, and_assoc, and_left_comm, and_comm]

theorem extensions_nodup (n : Nat) (m : Matrix) (k : Nat) : (extensions n m k).Nodup := by
  induction k with
  | zero => simp [extensions]
  | succ k ih =>
    rw [extensions, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro p _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).1)
        (List.nodup_range.filter _)
    · apply List.Pairwise.imp _ ih
      intro p q ne x hx y hy eq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).2

/-- One normalised graph code per class whenever each query seeks the
maximum over precisely its own relabellings. -/
def MaximumCode {α : Type} (le : α → α → Prop) (orbit : α → Prop) (a : α) : Prop :=
  orbit a ∧ ∀ x, orbit x → le x a

theorem maximum_unique {α : Type} {le : α → α → Prop}
    (anti : ∀ a b, le a b → le b a → a = b) {orbit : α → Prop} {a b : α}
    (ha : MaximumCode le orbit a) (hb : MaximumCode le orbit b) : a = b :=
  anti a b (hb.2 _ ha.1) (ha.2 _ hb.1)

/-- A rival row can be suspended until its entries are known.
When the first difference is found, the tail cannot change the result. -/
theorem first_difference (common a b : List Nat) {i j : Nat} (h : i < j) :
    common ++ i :: a < common ++ j :: b := by
  induction common with
  | nil => exact List.Lex.rel h
  | cons x xs ih => exact List.Lex.cons ih

/-- Sorting a suffix cell maximises its contribution before the next
cell or row is examined. Ties are exactly equal multiplicity strings. -/
theorem cell_maximum {x y : List Nat} (perm : x.Perm y) (sorted : y.Pairwise (· ≥ ·)) :
    x = y ∨ ∀ a b : List Nat, x ++ a < y ++ b := by
  induction y generalizing x with
  | nil => exact .inl perm.eq_nil
  | cons v ys ih =>
    cases x with
    | nil => simp at perm
    | cons u xs =>
      obtain ⟨largest, tail⟩ := List.pairwise_cons.mp sorted
      by_cases eq : u = v
      · subst u
        rcases ih perm.cons_inv tail with h | h
        · exact .inl (by rw [h])
        · exact .inr fun a b => List.Lex.cons (h a b)
      · have member := perm.subset List.mem_cons_self
        have le := largest u ((List.mem_cons.mp member).resolve_left eq)
        exact .inr fun _ _ => List.Lex.rel (show u < v by omega)

/-- A collection of relabellings can be split into disjoint or overlapping
branches. Discarding a branch requires that no member can improve the key. -/
theorem branch_bound {α : Type} (score : α → List Nat)
    (branches : List (List α)) (key : List Nat) :
    (∀ x ∈ branches.flatten, score x ≤ key) ↔
      ∀ branch ∈ branches, ∀ x ∈ branch, score x ≤ key := by
  simp only [List.mem_flatten]
  grind

/-- Each permutation of the edge list of fixed endpoints is allowed.
A vertex lift and all permutations over its fibre have exactly the same
images of flags after forgetting the edge index. -/
theorem fibre_lift {A B : Type} {π : A → B} {p : B → B} {u v w : A → A}
    (hu : ∀ a, π (u a) = p (π a)) (left : ∀ a, w (u a) = a)
    (right : ∀ a, u (w a) = a) :
    (∀ a, π (v a) = p (π a)) ↔ ∃ k : A → A, (∀ a, π (k a) = π a) ∧ v = k ∘ u := by
  constructor
  · intro hv
    refine ⟨v ∘ w, ?_, ?_⟩
    · intro a
      change π (v (w a)) = _
      rw [hv, ← hu, right]
    · funext a
      simp [Function.comp_def, left]
  · rintro ⟨k, hk, rfl⟩ a
    exact (hk _).trans (hu _)

end Canon.Quartic
