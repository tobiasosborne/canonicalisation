import Std

/-!
Bounded suffix counts for enumerating fusion paths. The sentinel budget+1 is
strictly larger than every accepted count. Knowing the positive support of each
suffix is enough to enumerate all paths in their original order.
-/
namespace Canon.FusionBudget

variable {α : Type} [DecidableEq α] (next : α → List α) (target : α)

def paths : Nat → α → List (List α)
  | 0, x => if x = target then [[]] else []
  | n+1, x => (next x).flatMap fun y => (paths n y).map (y :: ·)

def plus (budget a b : Nat) := min (a+b) (budget+1)

def row (budget : Nat) : Nat → α → Nat
  | 0, x => if x = target then 1 else 0
  | n+1, x => (next x).foldl (fun s y => plus budget s (row budget n y)) 0

omit [DecidableEq α] in
private theorem capped_sum {β : Type} (budget start : Nat) (xs : List α)
    (ys : α → List β) (bound : start ≤ budget+1) :
    xs.foldl (fun s x => plus budget s (min (ys x).length (budget+1))) start =
      min (start + (xs.flatMap ys).length) (budget+1) := by
  induction xs generalizing start with
  | nil =>
    simp
    omega
  | cons x xs ih =>
    rw [List.foldl_cons, List.flatMap_cons, List.length_append]
    specialize ih (plus budget start (min (ys x).length (budget+1))) (Nat.min_le_right ..)
    unfold plus at *
    omega

/-- At every suffix depth, every entry is exactly a clipped path count. -/
theorem exact_count (budget n : Nat) (x : α) :
    row next target budget n x =
      min (paths next target n x).length (budget+1) := by
  induction n generalizing x with
  | zero => by_cases h : x = target <;> simp [row, paths, h]
  | succ n ih =>
    rw [row, paths]
    have h := capped_sum budget 0 (next x) (fun y => (paths next target n y).map (y :: ·)) (Nat.zero_le _)
    simpa [List.length_map, ih] using h

theorem over_iff (budget n : Nat) (x : α) :
    row next target budget n x = budget+1 ↔ budget < (paths next target n x).length := by
  rw [exact_count]
  omega

theorem supported_iff (budget n : Nat) (x : α) :
    row next target budget n x ≠ 0 ↔ paths next target n x ≠ [] := by
  rw [exact_count]
  cases paths next target n x <;> simp

/-- Independent of clipping, skip precisely the extensions that cannot
finish. This even preserves the order of the surviving paths. -/
def pruned (budget : Nat) : Nat → α → List (List α)
  | 0, x => if x = target then [[]] else []
  | n+1, x => (next x).flatMap fun y =>
      if row next target budget n y = 0 then []
      else (pruned budget n y).map (y :: ·)

theorem prune_exact (budget n : Nat) (x : α) :
    pruned next target budget n x = paths next target n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pruned, paths]
    apply congrArg (List.flatMap · (next x))
    funext y
    rw [ih]
    split
    · rename_i h
      have empty := Classical.byContradiction fun ne =>
        ((supported_iff next target budget n y).mpr ne) h
      rw [empty, List.map_nil]
    · rfl

/-- A nonempty product at every charge makes an all-sentinel row absorbing. -/
theorem stop (nonempty : ∀ x, next x ≠ []) (budget n more : Nat)
    (saturated : ∀ x, row next target budget n x = budget+1) (x : α) :
    budget < (paths next target (n+more) x).length := by
  induction more generalizing x with
  | zero => exact (over_iff ..).mp (saturated x)
  | succ k ih =>
    rw [Nat.add_succ, paths]
    cases h : next x with
    | nil => exact (nonempty x h).elim
    | cons y ys =>
      rw [List.flatMap_cons, List.length_append, List.length_map]
      exact Nat.lt_of_lt_of_le (ih y) (Nat.le_add_right ..)

/-- On 32- and 64-bit targets even the sum of two sentinels fits in u128. -/
theorem fits {budget a b : Nat} (h : budget < 2^64) (ha : a ≤ budget+1) (hb : b ≤ budget+1) :
    budget < budget+1 ∧ a+b < 2^128 := by omega

end Canon.FusionBudget
