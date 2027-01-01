import Slots

/-! A criterion for reusing an embedded marked computation with ordered
products, and an exact weighted replay theorem. No QED constants enter. -/
namespace Forests

inductive Term (α : Type)
  | leaf (label : α)
  | join (port : α) (left right : Term α)
  | subtract (mark : α) (child : Term α)

structure Rules (α R : Type) where
  leaf : α → R
  join : α → R → R → R
  subtract : α → R → R

variable {α R ι : Type}

def rename (ρ : α → α) : Term α → Term α
  | .leaf x => .leaf (ρ x)
  | .join p t u => .join (ρ p) (rename ρ t) (rename ρ u)
  | .subtract m t => .subtract (ρ m) (rename ρ t)

def eval (f : Rules α R) : Term α → R
  | .leaf x => f.leaf x
  | .join p t u => f.join p (eval f t) (eval f u)
  | .subtract m t => f.subtract m (eval f t)

/-- Transport may depend on the whole boundary of the subterm. The
commutation laws need only hold on reachable child values. -/
structure Compatible (f : Rules α R) (ρ : α → α) (τ : Term α → R → R) : Prop where
  leaf (x : α) : f.leaf (ρ x) = τ (.leaf x) (f.leaf x)
  glue (p : α) (t u : Term α) :
    f.join (ρ p) (τ t (eval f t)) (τ u (eval f u)) =
      τ (.join p t u) (f.join p (eval f t) (eval f u))
  localMap (m : α) (t : Term α) :
    f.subtract (ρ m) (τ t (eval f t)) =
      τ (.subtract m t) (f.subtract m (eval f t))

theorem reuse_iff (f : Rules α R) (ρ : α → α) (τ : Term α → R → R) :
    (∀ t, eval f (rename ρ t) = τ t (eval f t)) ↔ Compatible f ρ τ := by
  constructor
  · intro h
    constructor
    · intro x
      exact h (.leaf x)
    · intro p t u
      rw [← h t, ← h u]
      exact h (.join p t u)
    · intro m t
      rw [← h t]
      exact h (.subtract m t)
  · intro laws t
    induction t with
    | leaf x => exact laws.leaf x
    | join p t u ht hu =>
      simp only [rename, eval, ht, hu]
      exact laws.glue p t u
    | subtract m t ht =>
      simp only [rename, eval, ht]
      exact laws.localMap m t

variable [Lean.Grind.Ring R]

theorem total_perm {xs ys : List ι} (h : xs.Perm ys) (g : ι → R) :
    total xs g = total ys g := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [total, total, ih]
  | swap => simp only [total]; grind
  | trans _ _ left right => exact left.trans right

private theorem total_eq (xs : List ι) (g h : ι → R)
    (same : ∀ i ∈ xs, g i = h i) : total xs g = total xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, total, same x (by simp), ih (fun i hi => same i (by simp [hi]))]

structure Batch (α ι : Type) where
  representative : Term α
  occurrences : List ι

/-- Input occurrences can have distinct scalar or operator weights. The
coverage test uses permutation of the entire inventory, not set equality. -/
theorem weighted_replay (f : Rules α R) (ρ : ι → α → α)
    (τ : ι → Term α → R → R) (weight : ι → R)
    (source : ι → Term α) (inventory : List ι) (batches : List (Batch α ι))
    (cover : (batches.flatMap Batch.occurrences).Perm inventory)
    (images : ∀ b ∈ batches, ∀ i ∈ b.occurrences, rename (ρ i) b.representative = source i)
    (laws : ∀ i, Compatible f (ρ i) (τ i)) :
    total inventory (fun i => weight i * eval f (source i)) =
      total batches (fun b =>
        let value := eval f b.representative
        total b.occurrences (fun i => weight i * τ i b.representative value)) := by
  rw [← total_perm cover, total_flat]
  apply total_eq
  intro b hb
  apply total_eq
  intro i hi
  rw [← images b hb i hi, (reuse_iff f (ρ i) (τ i)).mpr (laws i)]

theorem scalar_fibre (rows : List ι) (weights : ι → R) (value : R) :
    total rows (fun i => weights i * value) = total rows weights * value := by
  induction rows with
  | nil => simp only [total]; grind
  | cons i rows ih => rw [total, total, ih]; grind

end Forests
