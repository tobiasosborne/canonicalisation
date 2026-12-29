import Canon.BlockInsert

/-!
# Products and nested exchanges on consecutive blocks

The mathematical family keeps one entry per labelled move, even when two
moves give the same signed image. The reference solver passes only summaries
between levels. It compares all insertion positions, while the Rust producer
uses a stable sort. Neither computation needs a group listing.
-/

namespace Canon.Blocks

inductive Shape where
  | empty
  | slot
  | row (left right : Shape)
  | copies (negative : Bool) (count : Nat) (child : Shape)
  deriving Repr

def Shape.width : Shape → Nat
  | .empty => 0
  | .slot => 1
  | .row l r => l.width + r.width
  | .copies _ k t => k * t.width

def Shape.valid : Shape → Bool
  | .empty | .slot => true
  | .row l r => l.valid && r.valid
  | .copies _ k t => t.valid && (decide (k ≤ 1) || decide (0 < t.width))

/-- The order formula counts occurrences, including distinct placements of
equal copies. The copy recursion is k! times the kth power. -/
def repetitions (size : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (i+1) * (size * repetitions size i)

def Shape.order : Shape → Nat
  | .empty | .slot => 1
  | .row l r => l.order * r.order
  | .copies _ k t => repetitions t.order k

def repeatFamily (e : Bool) (n : Nat) (f : Word → Family Word) :
    Nat → Word → Family (List Word)
  | 0, _ => [([],false)]
  | i+1, x => interleave e (f (x.take n)) (repeatFamily e n f i (x.drop n)) i

def repeatSolve (e : Bool) (n : Nat) (f : Word → Answer Word) :
    Nat → Word → Answer (List Word)
  | 0, _ => single []
  | i+1, x => insert e (f (x.take n)) (repeatSolve e n f i (x.drop n)) i

/-- Denotation. Enumerate independent child moves, then every permutation
by inserting the first original occurrence into a permuted tail. -/
def family : Shape → Word → Family Word
  | .empty, _ => [([],false)]
  | .slot, x => [(x,false)]
  | .row l r, x =>
    cross (· ++ ·) false (family l (x.take l.width)) (family r (x.drop l.width))
  | .copies e k t, x =>
    (repeatFamily e t.width (family t) k x).map fun v => (v.1.flatten, v.2)

def solve : Shape → Word → Answer Word
  | .empty, _ => single []
  | .slot, x => single x
  | .row l r, x =>
    combine (· ++ ·) false (solve l (x.take l.width)) (solve r (x.drop l.width))
  | .copies e k t, x =>
    project List.flatten (repeatSolve e t.width (solve t) k x)

private theorem slice_sizes {x : Word} {n m : Nat} (len : x.length = n + m) :
    (x.take n).length = n ∧ (x.drop n).length = m := by
  rw [List.length_take, List.length_drop]
  omega

private theorem repeats_exact {f : Word → Family Word} {s : Word → Answer Word}
    {n size : Nat} (ok : ∀ x : Word, x.length = n → Exact (f x) (s x) ∧
      Uniform n (f x) ∧ (f x).length = size) (e : Bool) (k : Nat)
    (x : Word) (len : x.length = k*n) :
    Exact (repeatFamily e n f k x) (repeatSolve e n s k x) ∧
    Rectangle n k (repeatFamily e n f k x) ∧
    (repeatFamily e n f k x).length = repetitions size k := by
  induction k generalizing x with
  | zero => exact ⟨single_exact _, by simp [Rectangle, repeatFamily], rfl⟩
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm] at len
    obtain ⟨front, back⟩ := slice_sizes len
    obtain ⟨head, uniform, length⟩ := ok _ front
    obtain ⟨tail, rect, total⟩ := ih _ back
    rw [repeatFamily, repeatSolve]
    exact ⟨insert_exact head tail rect (Nat.le_refl _),
      rectangle_insert uniform rect (Nat.le_refl _),
      by rw [interleave_length, length, total, repetitions]⟩

theorem solve_spec (t : Shape) (x : Word) (len : x.length = t.width) :
    Exact (family t x) (solve t x) ∧ Uniform t.width (family t x) ∧
      (family t x).length = t.order := by
  induction t generalizing x with
  | empty => exact ⟨single_exact _, by simp [Uniform, family, Shape.width], rfl⟩
  | slot => exact ⟨single_exact _, by simpa [Uniform, family] using len, rfl⟩
  | row l r il ir =>
    rw [Shape.width] at len
    obtain ⟨front, back⟩ := slice_sizes len
    obtain ⟨left, sizeL, totalL⟩ := il _ front
    obtain ⟨right, sizeR, totalR⟩ := ir _ back
    rw [family, solve]
    refine ⟨append_exact left right sizeL, ?_, by rw [length_cross, totalL, totalR, Shape.order]⟩
    intro w hw
    obtain ⟨u, hu, mem⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    simp only [List.length_append, sizeL u hu, sizeR v hv, Shape.width]
  | copies e k t ih =>
    obtain ⟨h, rect, size⟩ := repeats_exact ih e k x len
    rw [family, solve]
    refine ⟨flatten_exact h rect, ?_, (List.length_map _).trans size⟩
    intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
    obtain ⟨count, widths⟩ := rect _ hu
    have eq := List.map_congr_left (g := fun _ => t.width) widths
    simp only [List.length_flatten, eq, List.map_const', List.sum_replicate_nat, count, Shape.width]

def check (t : Shape) (x : Word) : Option (Answer Word) :=
  if t.valid && x.length == t.width then some (solve t x) else none

/-- The sign specifies exactly the attainable parities at the minimum.
The mass counts all transports there, including both signs. -/
theorem blocks_exact {t : Shape} {x : Word} {a : Answer Word} (ok : check t x = some a) :
    t.valid = true ∧ x.length = t.width ∧ Exact (family t x) a ∧ a.total = t.order := by
  unfold check at ok
  split at ok
  · rename_i h
    cases ok
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨exact, _, total⟩ := solve_spec t x h.2
    exact ⟨h.1, h.2, exact, exact.total.symm.trans total⟩
  · contradiction

theorem check_complete {t : Shape} {x : Word} :
    (check t x).isSome ↔ t.valid = true ∧ x.length = t.width := by
  simp [check]

namespace Examples

private def pairs := Shape.copies false 3 (.copies true 2 .slot)

theorem tied : check pairs [4,1,0,2,1,4] = some ⟨[0,2,1,4,1,4],.negative,48,2⟩ := by
  decide +kernel

theorem odd : check (.copies true 3 .slot) [2,0,2] = some ⟨[0,2,2],.zero,6,2⟩ := by
  decide +kernel

theorem degenerate : check (.copies true 3 .empty) [] = none := by decide +kernel

end Examples
end Canon.Blocks
